#!/usr/bin/env python3
"""Renders the JUDGE table (docs/judge.json) to docs/judge.png, 1600x900, for an X post.

Usage: python3 -I scripts/judge-image.py [docs/judge.json] [docs/judge.png]

Standard library only, so the image can be regenerated anywhere without installing anything: the text is drawn from
the outlines in a TrueType font (DejaVu Sans; set JUDGE_FONT / JUDGE_FONT_BOLD to other .ttf files), rasterized with
anti-aliasing, and written as a PNG with zlib. Fails, instead of shrinking or cutting text, if a cell does not fit:
shorten the cell in the JSON.
"""
import json
import os
import struct
import sys
import zlib

W, H = 1600, 900
FONT = os.environ.get('JUDGE_FONT', '/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf')
FONT_BOLD = os.environ.get('JUDGE_FONT_BOLD', '/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf')

INK, MUTED, BG, STRIPE, RULE = (31, 35, 40), (89, 99, 110), (255, 255, 255), (243, 245, 248), (208, 215, 222)
STATUS = {  # status -> (label, colour)
    'proven': ('PROVEN', (26, 127, 55)),
    'assumed': ('ASSUMED', (154, 103, 0)),
    'tested': ('TESTED', (9, 105, 218)),
    'not proven': ('NOT PROVEN', (207, 34, 46)),
}


# ---------------------------------------------------------------- TrueType outlines
class Font:
    def __init__(self, path):
        self.d = open(path, 'rb').read()
        n = struct.unpack_from('>H', self.d, 4)[0]
        self.t = {}
        for i in range(n):
            tag, _, off, length = struct.unpack_from('>4sIII', self.d, 12 + 16 * i)
            self.t[tag.decode('latin-1')] = off
        self.upem = self.u16(self.t['head'] + 18)
        self.loc_long = self.s16(self.t['head'] + 50) == 1
        self.nhm = self.u16(self.t['hhea'] + 34)
        self.ascent = self.s16(self.t['hhea'] + 4)
        self.descent = self.s16(self.t['hhea'] + 6)
        self.cmap = self._cmap()
        self.cache = {}

    def u16(self, o): return struct.unpack_from('>H', self.d, o)[0]
    def s16(self, o): return struct.unpack_from('>h', self.d, o)[0]
    def u32(self, o): return struct.unpack_from('>I', self.d, o)[0]

    def _cmap(self):
        base = self.t['cmap']
        subs = {}
        for i in range(self.u16(base + 2)):
            pid, eid, off = struct.unpack_from('>HHI', self.d, base + 4 + 8 * i)
            subs[(pid, eid)] = base + off
        m = {}
        if (3, 10) in subs and self.u16(subs[(3, 10)]) == 12:
            o = subs[(3, 10)]
            for g in range(self.u32(o + 12)):
                start, end, gid = struct.unpack_from('>III', self.d, o + 16 + 12 * g)
                for c in range(start, end + 1):
                    m[c] = gid + c - start
            return m
        o = subs[(3, 1)]
        assert self.u16(o) == 4
        segs = self.u16(o + 6) // 2
        ends, starts = o + 14, o + 16 + 2 * segs
        deltas, ranges = starts + 2 * segs, starts + 4 * segs
        for s in range(segs):
            start, end = self.u16(starts + 2 * s), self.u16(ends + 2 * s)
            delta, ro = self.s16(deltas + 2 * s), self.u16(ranges + 2 * s)
            for c in range(start, min(end, 0xFFFE) + 1):
                if ro == 0:
                    g = (c + delta) & 0xFFFF
                else:
                    g = self.u16(ranges + 2 * s + ro + 2 * (c - start))
                    g = (g + delta) & 0xFFFF if g else 0
                if g:
                    m[c] = g
        return m

    def advance(self, gid):
        return self.u16(self.t['hmtx'] + 4 * min(gid, self.nhm - 1))

    def _glyph_off(self, gid):
        loca = self.t['loca']
        if self.loc_long:
            a, b = self.u32(loca + 4 * gid), self.u32(loca + 4 * gid + 4)
        else:
            a, b = 2 * self.u16(loca + 2 * gid), 2 * self.u16(loca + 2 * gid + 2)
        return (self.t['glyf'] + a) if b > a else None

    def contours(self, gid):
        """The glyph's contours, each a list of (x, y, on_curve) in font units."""
        o = self._glyph_off(gid)
        if o is None:
            return []
        nc = self.s16(o)
        if nc >= 0:
            ends = [self.u16(o + 10 + 2 * i) for i in range(nc)]
            npts = ends[-1] + 1 if ends else 0
            p = o + 10 + 2 * nc
            p += 2 + self.u16(p)
            flags = []
            while len(flags) < npts:
                f = self.d[p]; p += 1
                flags.append(f)
                if f & 8:
                    flags.extend([f] * self.d[p]); p += 1
            xs, x = [], 0
            for f in flags:
                if f & 2:
                    v = self.d[p]; p += 1
                    x += v if f & 16 else -v
                elif not f & 16:
                    x += self.s16(p); p += 2
                xs.append(x)
            ys, y = [], 0
            for f in flags:
                if f & 4:
                    v = self.d[p]; p += 1
                    y += v if f & 32 else -v
                elif not f & 32:
                    y += self.s16(p); p += 2
                ys.append(y)
            out, s = [], 0
            for e in ends:
                out.append([(xs[i], ys[i], flags[i] & 1) for i in range(s, e + 1)])
                s = e + 1
            return out
        out, p = [], o + 10
        while True:  # composite glyph
            f, sub = self.u16(p), self.u16(p + 2); p += 4
            if f & 1:
                dx, dy = self.s16(p), self.s16(p + 2); p += 4
            else:
                dx, dy = struct.unpack_from('>bb', self.d, p); p += 2
            a, b, c, d = 1.0, 0.0, 0.0, 1.0
            if f & 8:
                a = d = self.s16(p) / 16384; p += 2
            elif f & 0x40:
                a, d = self.s16(p) / 16384, self.s16(p + 2) / 16384; p += 4
            elif f & 0x80:
                a, b, c, d = (self.s16(p + 2 * k) / 16384 for k in range(4)); p += 8
            if not f & 2:
                dx = dy = 0  # point matching: not used by the glyphs we draw
            for ct in self.contours(sub):
                out.append([(a * x + c * y + dx, b * x + d * y + dy, on) for x, y, on in ct])
            if not f & 0x20:
                return out

    def glyph(self, ch, px):
        """(coverage rows, left, top, advance) of `ch` at `px` pixels per em, baseline at y = 0."""
        key = (ch, px)
        if key in self.cache:
            return self.cache[key]
        gid = self.cmap.get(ord(ch), 0)
        sc = px / self.upem
        polys = []
        for ct in self.contours(gid):
            pts = [(x * sc, -y * sc, on) for x, y, on in ct]
            if not pts:
                continue
            # start at an on-curve point (or the midpoint of two off-curve ones)
            k = next((i for i, q in enumerate(pts) if q[2]), None)
            if k is None:
                a, b = pts[0], pts[1]
                pts = [((a[0] + b[0]) / 2, (a[1] + b[1]) / 2, 1)] + pts[1:] + [pts[0]]
            else:
                pts = pts[k:] + pts[:k]
            poly = [(pts[0][0], pts[0][1])]
            cur, ctrl = (pts[0][0], pts[0][1]), None
            for x, y, on in pts[1:] + [pts[0]]:
                if on:
                    if ctrl:
                        poly += quad(cur, ctrl, (x, y)); ctrl = None
                    else:
                        poly.append((x, y))
                    cur = (x, y)
                else:
                    if ctrl:
                        mid = ((ctrl[0] + x) / 2, (ctrl[1] + y) / 2)
                        poly += quad(cur, ctrl, mid); cur = mid
                    ctrl = (x, y)
            polys.append(poly)
        adv = self.advance(gid) * sc
        if not polys:
            self.cache[key] = ([], 0, 0, adv)
            return self.cache[key]
        xs = [p[0] for pl in polys for p in pl]; ys = [p[1] for pl in polys for p in pl]
        left, top = int(min(xs)) - 1, int(min(ys)) - 1
        w, h = int(max(xs)) - left + 2, int(max(ys)) - top + 2
        cov = raster([[(x - left, y - top) for x, y in pl] for pl in polys], w, h)
        self.cache[key] = (cov, left, top, adv)
        return self.cache[key]


def quad(p0, p1, p2, n=8):
    return [((1 - t) ** 2 * p0[0] + 2 * (1 - t) * t * p1[0] + t * t * p2[0],
             (1 - t) ** 2 * p0[1] + 2 * (1 - t) * t * p1[1] + t * t * p2[1]) for t in (i / n for i in range(1, n + 1))]


def raster(polys, w, h, ss=5):
    """Anti-aliased coverage (0..1) of the polygons (non-zero winding): `ss` sub-scanlines per row, exact in x."""
    edges = []
    for pl in polys:
        for (x0, y0), (x1, y1) in zip(pl, pl[1:] + pl[:1]):
            if y0 != y1:
                edges.append((x0, y0, x1, y1, 1) if y0 < y1 else (x1, y1, x0, y0, -1))
    cov = [[0.0] * w for _ in range(h)]
    for row in range(h):
        acc = cov[row]
        for k in range(ss):
            yc = row + (k + 0.5) / ss
            xs = sorted((x0 + (yc - y0) * (x1 - x0) / (y1 - y0), d) for x0, y0, x1, y1, d in edges if y0 <= yc < y1)
            wind = 0
            for i, (x, d) in enumerate(xs):
                wind += d
                if wind and i + 1 < len(xs):
                    span(acc, x, xs[i + 1][0], 1 / ss)
    return cov


def span(acc, a, b, wgt):
    if b <= a:
        return
    ia, ib = int(a), int(b)
    if ia == ib:
        acc[ia] += (b - a) * wgt; return
    acc[ia] += (ia + 1 - a) * wgt
    for i in range(ia + 1, min(ib, len(acc))):
        acc[i] += wgt
    if ib < len(acc):
        acc[ib] += (b - ib) * wgt


# ---------------------------------------------------------------- canvas
class Canvas:
    def __init__(self):
        self.px = bytearray(bytes(BG) * (W * H))

    def blend(self, x, y, col, a):
        if 0 <= x < W and 0 <= y < H and a > 0:
            a = min(a, 1.0); i = 3 * (y * W + x)
            for c in range(3):
                self.px[i + c] = round(self.px[i + c] * (1 - a) + col[c] * a)

    def rect(self, x, y, w, h, col):
        row = bytes(col) * w
        for yy in range(y, y + h):
            i = 3 * (yy * W + x); self.px[i:i + 3 * w] = row

    def pill(self, x, y, w, h, col):
        r = h / 2
        for yy in range(y, y + h):
            for xx in range(x, x + w):
                cx = min(max(xx + 0.5, x + r), x + w - r); cy = y + r
                dist = ((xx + 0.5 - cx) ** 2 + (yy + 0.5 - cy) ** 2) ** 0.5
                self.blend(xx, yy, col, r - dist + 0.5)

    def text(self, font, s, px, x, base, col):
        for ch in s:
            cov, left, top, adv = font.glyph(ch, px)
            ox, oy = round(x) + left, base + top
            for j, row in enumerate(cov):
                for i, a in enumerate(row):
                    if a > 0.004:
                        self.blend(ox + i, oy + j, col, a)
            x += adv
        return x

    def png(self, path):
        raw = b''.join(b'\x00' + bytes(self.px[3 * W * y:3 * W * (y + 1)]) for y in range(H))
        chunk = lambda t, d: struct.pack('>I', len(d)) + t + d + struct.pack('>I', zlib.crc32(t + d))
        with open(path, 'wb') as f:
            f.write(b'\x89PNG\r\n\x1a\n' + chunk(b'IHDR', struct.pack('>IIBBBBB', W, H, 8, 2, 0, 0, 0)) +
                    chunk(b'IDAT', zlib.compress(raw, 9)) + chunk(b'IEND', b''))


def width(font, s, px):
    return sum(font.glyph(ch, px)[3] for ch in s)


def main():
    src = sys.argv[1] if len(sys.argv) > 1 else 'docs/judge.json'
    out = sys.argv[2] if len(sys.argv) > 2 else 'docs/judge.png'
    data = json.load(open(src, encoding='utf-8'))
    reg, bold = Font(FONT), Font(FONT_BOLD)
    cv = Canvas()
    M = 56
    cv.text(bold, data['title'], 46, M, M + 40, INK)
    cv.text(reg, data['subtitle'], 26, M, M + 82, MUTED)
    rows = data['rows']
    cols = [(M, 'item'), (M + 700, 'status'), (M + 930, 'evidence')]
    col_w = [680, 200, W - M - (M + 930)]
    top, rh, fs = M + 120, (H - (M + 120) - 64) // (len(rows) + 1), 32
    for (x, name), cw in zip(cols, col_w):
        cv.text(bold, name.upper(), 24, x + (0 if name != 'status' else (cw - width(bold, "STATUS", 24)) / 2),
                top + rh // 2 + 8, MUTED)
    cv.rect(M, top + rh - 2, W - 2 * M, 2, RULE)
    for k, r in enumerate(rows):
        y = top + rh * (k + 1)
        if k % 2:
            cv.rect(M, y, W - 2 * M, rh, STRIPE)
        label, colr = STATUS[r['status']]
        base = y + rh // 2 + 10
        for txt, (x, name), cw, f in ((r['item'], cols[0], col_w[0], reg), (r['evidence'], cols[2], col_w[2], reg)):
            if width(f, txt, fs) > cw:
                sys.exit(f'judge-image: "{txt}" is wider than its column ({width(f, txt, fs):.0f} > {cw} px)')
            cv.text(f, txt, fs, x, base, INK)
        pw, ph = 196, rh - 14
        cv.pill(cols[1][0] + (col_w[1] - pw) // 2, y + 7, pw, ph, colr)
        lw = width(bold, label, 24)
        cv.text(bold, label, 24, cols[1][0] + (col_w[1] - lw) / 2, y + rh // 2 + 8, (255, 255, 255))
    cv.text(reg, data['footer'], 21, M, H - 26, MUTED)
    cv.png(out)
    print(f'{out}: {W}x{H}, {len(rows)} rows')


if __name__ == '__main__':
    main()
