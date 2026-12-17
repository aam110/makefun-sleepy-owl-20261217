// Sleepy owl barista pouring a hilariously crooked latte heart.
// Pure stdlib rasterizer: supersampled shapes, seeded texture, own PNG encoder.
import { writeFileSync, mkdirSync } from "node:fs";
import { join } from "node:path";
import { deflateSync } from "node:zlib";

const S = 1024;            // final size
const SS = 2;              // supersample factor
const W = S * SS, H = S * SS;
const buf = new Uint8ClampedArray(W * H * 4);

// deterministic PRNG (LCG) for texture only
let seed = 987654321;
function rnd() { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed / 0x7fffffff; }

type Col = [number, number, number];
function hex(h: string): Col {
  return [parseInt(h.slice(1, 3), 16), parseInt(h.slice(3, 5), 16), parseInt(h.slice(5, 7), 16)];
}
function mix(a: Col, b: Col, t: number): Col {
  return [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t];
}
function px(x: number, y: number, c: Col, a: number) {
  if (x < 0 || y < 0 || x >= W || y >= H || a <= 0) return;
  const i = (y * W + x) * 4, ia = 1 - a;
  buf[i] = c[0] * a + buf[i] * ia;
  buf[i + 1] = c[1] * a + buf[i + 1] * ia;
  buf[i + 2] = c[2] * a + buf[i + 2] * ia;
  buf[i + 3] = 255;
}

// filled rotated ellipse (coords in 1024 space)
function ell(cx: number, cy: number, rx: number, ry: number, rot: number, c: Col, a = 1) {
  const cs = Math.cos(rot), sn = Math.sin(rot);
  const ex = Math.sqrt((rx * cs) ** 2 + (ry * sn) ** 2), ey = Math.sqrt((rx * sn) ** 2 + (ry * cs) ** 2);
  const x0 = Math.max(0, Math.floor((cx - ex) * SS)), x1 = Math.min(W - 1, Math.ceil((cx + ex) * SS));
  const y0 = Math.max(0, Math.floor((cy - ey) * SS)), y1 = Math.min(H - 1, Math.ceil((cy + ey) * SS));
  for (let y = y0; y <= y1; y++) {
    const dy = y / SS - cy;
    for (let x = x0; x <= x1; x++) {
      const dx = x / SS - cx;
      const u = (dx * cs + dy * sn) / rx, v = (-dx * sn + dy * cs) / ry;
      const d = u * u + v * v;
      if (d <= 1) px(x, y, c, a * Math.min(1, (1 - d) * 40 + 0.5));
    }
  }
}
const circ = (cx: number, cy: number, r: number, c: Col, a = 1) => ell(cx, cy, r, r, 0, c, a);

// scanline polygon fill
function poly(pts: number[][], c: Col, a = 1) {
  let mnY = 1e9, mxY = -1e9;
  for (const p of pts) { mnY = Math.min(mnY, p[1]); mxY = Math.max(mxY, p[1]); }
  const y0 = Math.max(0, Math.floor(mnY * SS)), y1 = Math.min(H - 1, Math.ceil(mxY * SS));
  const n = pts.length;
  for (let y = y0; y <= y1; y++) {
    const yy = y / SS, xs: number[] = [];
    for (let i = 0, j = n - 1; i < n; j = i++) {
      const [xi, yi] = pts[i], [xj, yj] = pts[j];
      if ((yi > yy) !== (yj > yy)) xs.push(xi + ((yy - yi) / (yj - yi)) * (xj - xi));
    }
    xs.sort((p, q) => p - q);
    for (let k = 0; k + 1 < xs.length; k += 2) {
      const xa = Math.max(0, Math.round(xs[k] * SS)), xb = Math.min(W - 1, Math.round(xs[k + 1] * SS));
      for (let x = xa; x <= xb; x++) px(x, y, c, a);
    }
  }
}
function rrect(x: number, y: number, w: number, h: number, r: number, c: Col, a = 1) {
  poly([[x + r, y], [x + w - r, y], [x + w, y + r], [x + w, y + h - r], [x + w - r, y + h], [x + r, y + h], [x, y + h - r], [x, y + r]], c, a);
  circ(x + r, y + r, r, c, a); circ(x + w - r, y + r, r, c, a);
  circ(x + r, y + h - r, r, c, a); circ(x + w - r, y + h - r, r, c, a);
}
// thick polyline with round joints; w0->w1 taper
function stroke(pts: number[][], w0: number, c: Col, a = 1, w1 = -1) {
  if (w1 < 0) w1 = w0;
  let total = 0; const seg: number[] = [];
  for (let i = 1; i < pts.length; i++) { const d = Math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]); seg.push(d); total += d; }
  let done = 0;
  for (let i = 1; i < pts.length; i++) {
    const [ax, ay] = pts[i - 1], [bx, by] = pts[i], d = seg[i - 1];
    const steps = Math.max(1, Math.ceil(d / 2));
    for (let s = 0; s <= steps; s++) {
      const t = s / steps, gt = total ? (done + d * t) / total : 0;
      circ(ax + (bx - ax) * t, ay + (by - ay) * t, (w0 + (w1 - w0) * gt) / 2, c, a);
    }
    done += d;
  }
}
function bez(p0: number[], p1: number[], p2: number[], p3: number[], n = 40): number[][] {
  const out: number[][] = [];
  for (let i = 0; i <= n; i++) {
    const t = i / n, u = 1 - t;
    out.push([
      u ** 3 * p0[0] + 3 * u * u * t * p1[0] + 3 * u * t * t * p2[0] + t ** 3 * p3[0],
      u ** 3 * p0[1] + 3 * u * u * t * p1[1] + 3 * u * t * t * p2[1] + t ** 3 * p3[1],
    ]);
  }
  return out;
}
function arc(cx: number, cy: number, rx: number, ry: number, a0: number, a1: number, w: number, c: Col, alpha = 1) {
  const pts: number[][] = [], n = Math.max(8, Math.floor(Math.abs(a1 - a0) * 40));
  for (let i = 0; i <= n; i++) { const t = a0 + (a1 - a0) * (i / n); pts.push([cx + rx * Math.cos(t), cy + ry * Math.sin(t)]); }
  stroke(pts, w, c, alpha);
}
function glow(cx: number, cy: number, r: number, c: Col, a: number) {
  for (let i = 6; i >= 1; i--) ell(cx, cy, (r * i) / 6, (r * i) / 6, 0, c, a / 6);
}
function rotPt(x: number, y: number, cx: number, cy: number, rot: number): number[] {
  const cs = Math.cos(rot), sn = Math.sin(rot), dx = x - cx, dy = y - cy;
  return [cx + dx * cs - dy * sn, cy + dx * sn + dy * cs];
}

// palette
const INK = hex("#4a2a1c"), CREAM = hex("#fff3dd"), PAPER = hex("#f8e7c8");
const WALLT = hex("#f6cf9e"), WALLB = hex("#e09a68");
const WOOD = hex("#8a5a36"), WOODD = hex("#6e4527"), WOODL = hex("#a87448");
const FEATH = hex("#a06a42"), FEATHD = hex("#7c4f30"), FEATHL = hex("#bd8858");
const BELLY = hex("#f6e3c0"), APRON = hex("#4e8577"), APROND = hex("#3a6a5f");
const TEAL = hex("#2f6f6a"), TEALD = hex("#235650"), TERRA = hex("#c85a3e");
const COFFEE = hex("#5a3420"), CREMA = hex("#b97e46"), MILK = hex("#fff8ec");
const STEEL = hex("#cfd9dd"), STEELD = hex("#93a7ad"), STEELL = hex("#f2f7f8");
const PINK = hex("#f2a08c"), ORANGE = hex("#e8913a"), GOLD = hex("#f4b942");

// ---------- background: warm wall, cool dawn window ----------
for (let y = 0; y < H; y++) {
  const t = y / H, c = mix(WALLT, WALLB, Math.pow(t, 1.2));
  for (let x = 0; x < W; x++) {
    const v = 1 - 0.16 * Math.hypot(x / W - 0.42, y / H - 0.38);
    px(x, y, [c[0] * v, c[1] * v, c[2] * v], 1);
  }
}
// subtle wall dot pattern
for (let gy = 0; gy < 13; gy++) for (let gx = 0; gx < 13; gx++) {
  const x = 40 + gx * 80 + (gy % 2) * 40, y = 36 + gy * 80;
  circ(x, y, 5, hex("#ffffff"), 0.10); circ(x + 3, y + 3, 5, hex("#8a4a26"), 0.08);
}
// arched dawn window, right
(function window_() {
  const frame = hex("#6e4527");
  poly([[716, 448], [716, 190], [748, 96], [856, 52], [964, 96], [996, 190], [996, 448]], frame);
  // glass gradient via stacked bands clipped by inner arch poly rows
  const inner = [[734, 430], [734, 196], [762, 112], [856, 72], [950, 112], [978, 196], [978, 430]];
  for (let i = 0; i < 36; i++) {
    const t = i / 36, yA = 72 + t * 358, yB = 72 + (i + 1) / 36 * 358;
    const c = mix(hex("#a8d4e6"), hex("#f6c98b"), Math.pow(t, 1.6));
    // approximate clip: shrink x-range near arch top
    const shrink = yA < 200 ? (200 - yA) * 0.55 : 0;
    poly([[734 + shrink, yA], [978 - shrink, yA], [978, yB], [734, yB]], c);
  }
  poly(inner, hex("#ffffff"), 0.0);
  // low sun + hills + birds
  glow(900, 356, 120, hex("#ffd98a"), 0.55);
  circ(900, 356, 44, hex("#ffe9b0"));
  poly([[734, 430], [734, 392], [800, 362], [880, 384], [978, 368], [978, 430]], hex("#7fa8a0"));
  poly([[734, 430], [734, 410], [820, 388], [910, 406], [978, 396], [978, 430]], hex("#4c7a72"));
  for (const [bx, by, s] of [[792, 168, 15], [838, 132, 11], [770, 220, 9]] as number[][]) {
    arc(bx - s, by, s, s * 0.62, Math.PI * 1.08, Math.PI * 1.92, 4.5, hex("#3c5a66"));
    arc(bx + s, by, s, s * 0.62, Math.PI * 1.08, Math.PI * 1.92, 4.5, hex("#3c5a66"));
  }
  // mullions + sill + curtain
  stroke([[856, 66], [856, 430]], 13, frame);
  stroke([[734, 262], [978, 262]], 13, frame);
  rrect(700, 430, 312, 30, 10, WOODD); rrect(700, 430, 312, 12, 6, WOODL);
  poly([[716, 70], [786, 92], [762, 300], [724, 380], [716, 300]], TERRA);
  poly([[996, 70], [946, 92], [962, 280], [990, 360], [996, 280]], TERRA);
  for (let i = 0; i < 4; i++) stroke(bez([736 + i * 12, 96], [728 + i * 12, 200], [736 + i * 10, 300], [730 + i * 9, 366]), 5, hex("#a8432c"), 0.7);
  // plant on sill
  poly([[748, 430], [756, 392], [800, 392], [808, 430]], TERRA);
  for (const [lx, ly, r] of [[762, 372, -0.7], [780, 356, -0.2], [798, 370, 0.5], [772, 382, -1.1], [792, 384, 0.9]] as number[][])
    ell(lx, ly, 13, 30, r, hex("#4e8a5a"));
})();

// shelf of cups + jars, upper left
(function shelf() {
  ell(196, 268, 190, 16, 0, hex("#7a3f1e"), 0.35);
  rrect(28, 238, 340, 24, 8, WOODD); rrect(28, 238, 340, 9, 4, WOODL);
  poly([[58, 262], [86, 262], [58, 300]], WOODD); poly([[338, 262], [310, 262], [338, 300]], WOODD);
  const cupCols = [TEAL, TERRA, GOLD, hex("#7a9cc4")];
  cupCols.forEach((c, i) => {
    const x = 66 + i * 62;
    poly([[x, 196], [x + 44, 196], [x + 40, 238], [x + 4, 238]], c);
    ell(x + 22, 196, 22, 6, 0, mix(c, CREAM, 0.45));
    arc(x + 50, 216, 11, 13, -1.2, 1.2, 6, c);
    stroke([[x + 8, 212], [x + 36, 212]], 5, CREAM, 0.75);
  });
  // bean jar
  rrect(322, 168, 44, 70, 9, hex("#cfe4e2"), 0.85);
  for (let i = 0; i < 26; i++) ell(330 + rnd() * 28, 196 + rnd() * 36, 7, 5, rnd() * 3, hex("#5a3420"), 0.95);
  rrect(318, 156, 52, 16, 6, WOODD);
  // hanging plant
  stroke([[52, 0], [52, 74]], 4, WOODD);
  poly([[24, 74], [80, 74], [70, 116], [34, 116]], hex("#b4653f"));
  for (let i = 0; i < 9; i++) {
    const a = -2.6 + i * 0.42;
    ell(52 + Math.cos(a) * 34, 78 + Math.sin(a) * 20 + 14, 11, 26, a + 1.57, i % 2 ? hex("#5d9a68") : hex("#4e8a5a"));
  }
  stroke(bez([38, 112], [26, 160], [40, 196], [30, 232]), 5, hex("#4e8a5a"));
  stroke(bez([66, 112], [78, 150], [64, 188], [74, 220]), 5, hex("#5d9a68"));
})();

// hanging lamp, centre top
(function lamp() {
  glow(596, 196, 210, hex("#ffce7a"), 0.5);
  stroke([[596, 0], [596, 96]], 7, INK);
  poly([[596, 92], [520, 196], [672, 196]], TERRA);
  poly([[596, 92], [556, 196], [636, 196]], hex("#d96f4e"));
  ell(596, 196, 76, 15, 0, hex("#8a3a26"));
  circ(596, 206, 30, hex("#ffe6a8")); circ(596, 200, 19, hex("#fff6d8"));
  arc(596, 130, 44, 30, Math.PI * 1.15, Math.PI * 1.7, 7, CREAM, 0.5);
})();
// bunting flags top-left to lamp (plain, no text)
(function bunting() {
  const cols = [TEAL, GOLD, TERRA, hex("#7a9cc4"), APRON];
  const line = bez([0, 26], [180, 96], [420, 96], [590, 40], 60);
  stroke(line, 4, INK, 0.65);
  for (let i = 0; i < 9; i++) {
    const p = line[4 + i * 6], q = line[9 + i * 6];
    poly([p, q, [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2 + 52]], cols[i % cols.length]);
  }
})();

// ---------- counter ----------
(function counter() {
  poly([[0, 824], [1024, 824], [1024, 1024], [0, 1024]], WOODD);
  poly([[0, 800], [1024, 800], [1024, 846], [0, 846]], WOOD);
  poly([[0, 800], [1024, 800], [1024, 816], [0, 816]], WOODL);
  for (let i = 0; i < 5; i++) stroke([[0, 880 + i * 34], [1024, 874 + i * 34]], 4, hex("#5d3a20"), 0.55);
  for (let i = 0; i < 46; i++) { // wood grain
    const y = 856 + rnd() * 156, x = rnd() * 900;
    stroke(bez([x, y], [x + 40, y - 4 + rnd() * 8], [x + 90, y + 4 - rnd() * 8], [x + 130 + rnd() * 60, y]), 2.5, rnd() > 0.5 ? WOODL : hex("#5d3a20"), 0.4);
  }
  for (let i = 0; i < 4; i++) rrect(36 + i * 256, 876, 208, 116, 12, hex("#7c4f2c"), 0.55);
  glow(596, 830, 330, hex("#ffce7a"), 0.28);
})();

// ---------- the sleepy owl (standing on the counter, leaning in) ----------
(function owl() {
  ell(352, 852, 215, 30, 0, hex("#3d2113"), 0.4); // contact shadow
  // tail feathers peeking left
  for (const [tx, ty, r] of [[150, 760, 0.9], [138, 716, 1.25], [158, 800, 0.55]] as number[][])
    ell(tx, ty, 26, 78, r, FEATHD);
  // body (dark outline pass, then fill, then light side)
  ell(352, 648, 212, 222, 0.06, INK);
  ell(352, 648, 202, 212, 0.06, FEATH);
  ell(292, 620, 128, 178, 0.18, FEATHL, 0.55);
  ell(440, 700, 96, 150, -0.15, FEATHD, 0.45);
  // belly
  ell(368, 690, 132, 152, 0.05, BELLY);
  // feather scallops on body sides
  for (let row = 0; row < 5; row++) for (let k = 0; k < 3; k++) {
    arc(196 + k * 34, 560 + row * 52, 20, 15, 0.15 * Math.PI, 0.85 * Math.PI, 5, FEATHD, 0.5);
    arc(478 + k * 30, 548 + row * 50, 18, 14, 0.15 * Math.PI, 0.85 * Math.PI, 5, hex("#5f3c22"), 0.45);
  }
  // apron: bib + skirt + straps + pocket + moon pin
  poly([[282, 520], [452, 506], [486, 700], [462, 838], [272, 838], [250, 696]], INK);
  poly([[290, 528], [446, 514], [476, 698], [454, 828], [280, 828], [260, 694]], APRON);
  poly([[290, 528], [368, 520], [366, 828], [280, 828], [260, 694]], mix(APRON, CREAM, 0.16));
  stroke(bez([300, 530], [286, 452], [330, 420], [366, 414]), 17, APROND);
  stroke(bez([438, 516], [452, 446], [420, 416], [392, 412]), 17, APROND);
  stroke([[262, 640], [478, 626]], 15, APROND); // waist tie
  circ(262, 640, 17, APROND);
  poly([[262, 640], [216, 612], [224, 664]], APROND); // bow loops
  poly([[262, 640], [222, 676], [256, 690]], APROND);
  // stitched edge (dashes)
  for (let i = 0; i < 12; i++) stroke([[282 + i * 2, 548 + i * 23], [282 + i * 2, 560 + i * 23]], 4, CREAM, 0.8);
  for (let i = 0; i < 12; i++) stroke([[452 - i * 1, 534 + i * 23], [452 - i * 1, 546 + i * 23]], 4, CREAM, 0.8);
  // pocket with spoon + beans
  poly([[322, 712], [424, 706], [416, 796], [330, 800]], APROND);
  poly([[322, 712], [424, 706], [420, 728], [326, 734]], mix(APRON, CREAM, 0.25));
  for (let i = 0; i < 7; i++) stroke([[336 + i * 13, 716], [336 + i * 13, 726]], 4, CREAM, 0.85);
  stroke([[398, 712], [414, 656]], 9, STEELD); ell(418, 644, 15, 21, 0.35, STEEL); ell(414, 640, 8, 13, 0.35, STEELL);
  ell(352, 706, 13, 9, 0.6, COFFEE); stroke([[344, 700], [360, 712]], 3.5, CREMA);
  // crescent moon pin (no text anywhere)
  circ(306, 648, 21, GOLD); circ(317, 640, 18, APRON);
  circ(338, 632, 5, GOLD);
  // feet on counter
  for (const fx of [292, 414]) {
    ell(fx, 846, 46, 17, 0, INK); ell(fx, 843, 42, 14, 0, ORANGE);
    for (const dx of [-26, 0, 26]) stroke([[fx + dx, 838], [fx + dx * 1.25, 856]], 6, hex("#c46f24"));
  }
  // left wing on hip (balancing, akimbo)
  ell(178, 664, 52, 128, 0.62, INK);
  ell(182, 660, 45, 120, 0.62, FEATHD);
  ell(168, 624, 26, 82, 0.62, FEATH, 0.8);
  for (let i = 0; i < 4; i++) stroke(bez([150 + i * 14, 700], [168 + i * 14, 752], [196 + i * 12, 782], [226 + i * 10, 792]), 5, hex("#5f3c22"), 0.55);

  // ---- head, tilted toward the mug ----
  const HX = 366, HY = 392, TILT = 0.10;
  // ruffled tufts at odd angles (behind head)
  const tufts: number[][] = [
    [238, 238, -0.85, 96], [296, 206, -0.35, 112], [366, 196, 0.12, 88],
    [438, 212, 0.62, 104], [496, 256, 1.05, 84], [520, 330, 1.45, 66],
    [212, 320, -1.35, 70], [330, 188, -0.95, 74], [470, 196, 1.25, 62],
  ];
  for (const [tx, ty, r, len] of tufts) {
    const bx = tx - Math.sin(r) * len * 0.28, by = ty + Math.cos(r) * len * 0.28;
    const ex = tx + Math.sin(r) * len * 0.72, ey = ty - Math.cos(r) * len * 0.72;
    const mx = (bx + ex) / 2 + Math.cos(r) * 14, my = (by + ey) / 2 + Math.sin(r) * 14;
    stroke(bez([bx, by], [mx, my], [ex, ey], [ex, ey], 20), 40, INK, 1, 5);
    stroke(bez([bx, by], [mx, my], [ex, ey], [ex, ey], 20), 30, FEATHD, 1, 4);
    stroke(bez([bx - 5, by - 4], [mx - 5, my - 4], [ex, ey], [ex, ey], 20), 13, FEATHL, 0.8, 3);
  }
  // one droopy sleepy feather flopping over the forehead
  stroke(bez([392, 206], [430, 238], [428, 282], [398, 300]), 26, FEATHD);
  stroke(bez([392, 206], [424, 236], [420, 274], [396, 292]), 13, FEATHL);
  ell(HX, HY, 224, 206, TILT, INK);
  ell(HX, HY, 214, 196, TILT, FEATH);
  ell(HX - 66, HY - 58, 140, 118, TILT, FEATHL, 0.55);
  ell(HX + 118, HY + 66, 104, 116, TILT, FEATHD, 0.4);
  // scallop texture on crown/cheeks
  for (let row = 0; row < 3; row++) for (let k = 0; k < 6; k++)
    arc(238 + k * 52 + row * 18, 252 + row * 34, 24, 16, 0.1 * Math.PI, 0.9 * Math.PI, 5, FEATHD, 0.4);
  for (let k = 0; k < 3; k++) {
    arc(190, 420 + k * 44, 20, 15, 0.1 * Math.PI, 0.9 * Math.PI, 5, FEATHD, 0.45);
    arc(548, 404 + k * 44, 20, 15, 0.1 * Math.PI, 0.9 * Math.PI, 5, hex("#5f3c22"), 0.45);
  }
  // heart-shaped facial discs
  ell(300, 398, 104, 100, TILT, BELLY);
  ell(448, 384, 100, 97, TILT, BELLY);
  ell(376, 468, 118, 86, TILT, BELLY);
  ell(300, 398, 104, 100, TILT, hex("#ffffff"), 0.18);
  // blush
  ell(238, 470, 40, 24, 0.2, PINK, 0.75);
  ell(512, 448, 38, 23, 0.2, PINK, 0.75);
  // brows: one drooping sleepy, one raised in concentration
  stroke(bez([228, 330], [282, 306], [336, 312], [368, 336]), 13, FEATHD);
  stroke(bez([404, 300], [456, 276], [508, 284], [534, 310]), 13, FEATHD);

  // LEFT eye: half-shut, heavy lid + lashes
  ell(300, 402, 52, 54, 0, INK);
  ell(300, 406, 46, 48, 0, hex("#2e1a12"));
  ell(300, 424, 30, 26, 0, hex("#5a3420"));            // iris low (looking down)
  circ(300, 430, 15, hex("#160b06"));
  circ(288, 416, 9, hex("#ffffff")); circ(314, 438, 5, hex("#ffffff"), 0.9);
  // lid covering top ~60%
  ell(300, 374, 56, 46, 0, FEATH);
  ell(292, 360, 42, 30, -0.15, FEATHL, 0.85);
  arc(300, 392, 48, 34, 0.12 * Math.PI, 0.88 * Math.PI, 6, FEATHD, 0.55);
  stroke(bez([248, 404], [282, 430], [322, 430], [352, 404]), 11, INK); // lash line
  for (const [lx, ly, dx] of [[262, 420, -14], [300, 430, -2], [338, 420, 12]] as number[][])
    stroke([[lx, ly], [lx + dx, ly + 20]], 7, INK);
  // sleepy crease under eye
  arc(300, 448, 40, 20, 0.15 * Math.PI, 0.85 * Math.PI, 5, hex("#c9a06a"), 0.8);

  // RIGHT eye: wide open, staring down at the heart
  ell(452, 388, 54, 57, 0, INK);
  ell(452, 388, 48, 51, 0, hex("#fffaf0"));
  ell(466, 404, 31, 33, 0, hex("#7a4a22"));
  circ(468, 406, 17, hex("#160b06"));
  circ(456, 390, 10, hex("#ffffff")); circ(480, 420, 6, hex("#ffffff"), 0.95);
  arc(452, 384, 50, 53, Math.PI * 1.02, Math.PI * 1.98, 9, INK); // upper lid line
  for (const [lx, ly, dx] of [[492, 352, 16], [468, 338, 8]] as number[][])
    stroke([[lx, ly], [lx + dx, ly - 18]], 7, INK);

  // beak: pursed in concentration, tongue tip peeking out
  poly([[376, 452], [414, 470], [392, 500], [356, 478]], INK);
  poly([[376, 456], [408, 472], [390, 494], [362, 476]], ORANGE);
  poly([[376, 456], [408, 472], [384, 478]], hex("#f7b25e"));
  stroke([[362, 478], [390, 494]], 5, hex("#b45f1c"));
  ell(410, 492, 17, 11, 0.7, hex("#f28ba0"));           // tongue tip
  ell(414, 488, 9, 6, 0.7, hex("#f9b3c1"));
  // chin fluff
  for (let k = 0; k < 5; k++) ell(322 + k * 26, 548 + (k % 2) * 8, 17, 26, (k - 2) * 0.28, BELLY);
})();

// ---------- oversized foreground mug + crooked heart ----------
const MUG = { x: 724, top: 684, rx: 232, ry: 82, bot: 958 };
(function mug() {
  ell(MUG.x, 972, 272, 40, 0, hex("#3d2113"), 0.42);            // shadow
  ell(MUG.x, 962, 258, 42, 0, INK);                              // saucer
  ell(MUG.x, 958, 248, 38, 0, hex("#e8dcc4"));
  ell(MUG.x, 956, 188, 27, 0, hex("#d8c8a8"));
  // handle (right)
  arc(MUG.x + MUG.rx - 6, 816, 74, 92, -1.25, 1.25, 40, INK);
  arc(MUG.x + MUG.rx - 6, 816, 74, 92, -1.25, 1.25, 30, TEAL);
  arc(MUG.x + MUG.rx - 2, 806, 70, 86, -1.1, 0.4, 10, mix(TEAL, CREAM, 0.4), 0.8);
  // body
  const body: number[][] = [];
  for (let i = 0; i <= 24; i++) { const t = i / 24, a = Math.PI * (1 - t); body.push([MUG.x + Math.cos(a) * MUG.rx, MUG.top + Math.sin(a) * 0 + 0]); }
  poly([[MUG.x - MUG.rx, MUG.top], [MUG.x + MUG.rx, MUG.top], [MUG.x + MUG.rx - 34, MUG.bot - 26],
        [MUG.x + 120, MUG.bot], [MUG.x - 120, MUG.bot], [MUG.x - MUG.rx + 34, MUG.bot - 26]], INK);
  poly([[MUG.x - MUG.rx + 9, MUG.top], [MUG.x + MUG.rx - 9, MUG.top], [MUG.x + MUG.rx - 42, MUG.bot - 32],
        [MUG.x + 112, MUG.bot - 9], [MUG.x - 112, MUG.bot - 9], [MUG.x - MUG.rx + 42, MUG.bot - 32]], TEAL);
  poly([[MUG.x - MUG.rx + 9, MUG.top], [MUG.x - 60, MUG.top], [MUG.x - 84, MUG.bot - 12],
        [MUG.x - 112, MUG.bot - 9], [MUG.x - MUG.rx + 42, MUG.bot - 32]], mix(TEAL, CREAM, 0.22));
  poly([[MUG.x + 130, MUG.top], [MUG.x + MUG.rx - 9, MUG.top], [MUG.x + MUG.rx - 42, MUG.bot - 32],
        [MUG.x + 112, MUG.bot - 9]], TEALD);
  // painted dots + stripe on mug (pattern, no logo)
  stroke([[MUG.x - MUG.rx + 26, 884], [MUG.x + MUG.rx - 40, 884]], 10, GOLD, 0.9);
  for (let i = 0; i < 7; i++) circ(MUG.x - 156 + i * 52, 812 + (i % 2) * 26, 11, CREAM, 0.9);
  for (let i = 0; i < 6; i++) circ(MUG.x - 130 + i * 52, 852 - (i % 2) * 8, 7, GOLD, 0.85);
  ell(MUG.x - 150, 790, 26, 92, 0.1, hex("#ffffff"), 0.20);      // gloss
  // rim + coffee surface
  ell(MUG.x, MUG.top, MUG.rx, MUG.ry, 0, INK);
  ell(MUG.x, MUG.top, MUG.rx - 9, MUG.ry - 8, 0, hex("#e8dcc4"));
  ell(MUG.x, MUG.top + 3, MUG.rx - 26, MUG.ry - 17, 0, CREMA);
  ell(MUG.x, MUG.top + 5, MUG.rx - 40, MUG.ry - 24, 0, COFFEE);
  ell(MUG.x - 40, MUG.top - 6, 130, 34, -0.06, hex("#7a4a2a"), 0.55);
  // crema swirls
  arc(MUG.x - 120, MUG.top + 18, 62, 20, 0.1, 2.6, 9, CREMA, 0.8);
  arc(MUG.x + 128, MUG.top + 26, 54, 17, 0.4, 3.0, 8, CREMA, 0.75);
  arc(MUG.x - 30, MUG.top + 44, 88, 22, 0.2, 2.4, 8, hex("#8a5a34"), 0.7);

  // THE CROOKED HEART: huge, tilted, right lobe drooping & sliding
  const heart: number[][] = [];
  for (let i = 0; i <= 90; i++) {
    const t = (i / 90) * Math.PI * 2;
    let hx = 16 * Math.sin(t) ** 3;
    let hy = 13 * Math.cos(t) - 5 * Math.cos(2 * t) - 2 * Math.cos(3 * t) - Math.cos(4 * t);
    hx *= 8.4; hy *= -5.9;                       // squash onto foam ellipse
    if (hx > 0) hy += hx * 0.34;                  // right lobe droops down
    if (hy > 30) hx += (hy - 30) * 0.95;          // tip slides sideways
    heart.push(rotPt(MUG.x - 20 + hx, MUG.top - 4 + hy, MUG.x, MUG.top, -0.24));
  }
  poly(heart.map(p => [p[0] + 7, p[1] + 8]), hex("#8a5a34"), 0.85);  // foam shadow
  poly(heart, MILK);
  stroke([...heart, heart[0]], 7, hex("#a86a38"), 0.95);
  poly(heart.map(p => [MUG.x + (p[0] - MUG.x) * 0.82, MUG.top + (p[1] - MUG.top) * 0.8 - 3]), hex("#ffffff"), 0.65);
  // foam blobs clinging to the heart + escaping splash
  for (const [bx, by, r] of [[MUG.x - 158, MUG.top - 34, 26], [MUG.x - 96, MUG.top - 52, 20],
      [MUG.x + 150, MUG.top + 30, 24], [MUG.x + 196, MUG.top + 6, 17]] as number[][]) {
    circ(bx, by, r, MILK); circ(bx - r * 0.3, by - r * 0.3, r * 0.45, hex("#ffffff"));
  }
  // splash escaping over the right rim + drip down the mug front
  ell(MUG.x + MUG.rx - 22, MUG.top + 14, 27, 17, 0.5, MILK);
  circ(MUG.x + MUG.rx + 26, MUG.top - 22, 13, MILK);
  circ(MUG.x + MUG.rx + 52, MUG.top + 8, 9, MILK);
  circ(MUG.x + MUG.rx + 8, MUG.top - 52, 8, MILK);
  stroke(bez([MUG.x + MUG.rx - 30, MUG.top + 26], [MUG.x + MUG.rx - 44, MUG.top + 96],
             [MUG.x + MUG.rx - 58, MUG.top + 150], [MUG.x + MUG.rx - 62, MUG.top + 182]), 12, MILK);
  circ(MUG.x + MUG.rx - 62, MUG.top + 190, 10, MILK);
  // foam puddle on saucer
  ell(MUG.x - 196, 950, 52, 14, 0, MILK, 0.95);
  circ(MUG.x - 238, 942, 10, MILK);
})();

// ---------- reaching wing + tilted pitcher + wobbling milk stream ----------
(function pour() {
  // long wing stretched out, gripping the pitcher handle
  stroke(bez([500, 612], [548, 540], [566, 492], [588, 452]), 74, INK);
  stroke(bez([500, 612], [548, 540], [566, 492], [588, 452]), 62, FEATHD);
  stroke(bez([492, 600], [536, 532], [556, 490], [578, 456]), 30, FEATH);
  for (let i = 0; i < 4; i++)
    stroke(bez([512 + i * 16, 576 - i * 30], [540 + i * 14, 540 - i * 28], [560 + i * 12, 506 - i * 26], [578 + i * 8, 478 - i * 22]), 5, hex("#5f3c22"), 0.55);

  // pitcher, tilted hard toward the mug (rotate local shape about its centre)
  const PX = 648, PY = 452, ROT = 0.62;
  const P = (x: number, y: number) => rotPt(PX + x, PY + y, PX, PY, ROT);
  ell(PX + 26, PY + 128, 92, 20, 0, hex("#3d2113"), 0.30);        // soft shadow
  // handle
  const handle = bez(P(-58, -34), P(-122, -18), P(-124, 52), P(-56, 66), 36);
  stroke(handle, 25, INK); stroke(handle, 17, STEELD); stroke(handle, 7, STEELL, 0.8);
  // body
  poly([P(-62, -52), P(62, -52), P(52, 78), P(26, 98), P(-26, 98), P(-52, 78)], INK);
  poly([P(-54, -46), P(54, -46), P(45, 74), P(22, 90), P(-22, 90), P(-45, 74)], STEEL);
  poly([P(-54, -46), P(-8, -46), P(-14, 90), P(-22, 90), P(-45, 74)], STEELL, 0.85);
  poly([P(24, -46), P(54, -46), P(45, 74), P(22, 90), P(14, 90)], STEELD, 0.8);
  // spout
  poly([P(38, -52), P(96, -78), P(102, -58), P(58, -28)], INK);
  poly([P(42, -50), P(92, -72), P(96, -58), P(58, -32)], STEEL);
  // milk surface inside, sloshing to the lip
  const lip = P(0, -50);
  ell(lip[0], lip[1], 56, 17, ROT, STEELD);
  const milkTop = P(10, -52);
  ell(milkTop[0], milkTop[1], 50, 14, ROT, MILK);
  const slosh = P(52, -60);
  ell(slosh[0], slosh[1], 24, 11, ROT, MILK);
  circ(P(78, -70)[0], P(78, -70)[1], 9, MILK);
  // grip feathers wrapped over handle
  for (let i = 0; i < 3; i++) {
    const g = P(-66, -6 + i * 26);
    ell(g[0], g[1], 17, 30, ROT + 0.5, FEATHD);
    ell(g[0] - 4, g[1] - 5, 9, 20, ROT + 0.5, FEATH, 0.85);
  }
  // shine streak
  stroke([P(-34, -30), P(-28, 66)], 10, hex("#ffffff"), 0.75);

  // wobbling milk stream: spout tip -> foam, diagonal with a wobble
  const tip = P(98, -64);
  const land: number[] = [MUG.x + 44, MUG.top - 30];
  const stream: number[][] = [];
  for (let i = 0; i <= 48; i++) {
    const t = i / 48;
    const x = tip[0] + (land[0] - tip[0]) * t + Math.sin(t * 9.5) * 13 * Math.sin(t * Math.PI);
    const y = tip[1] + (land[1] - tip[1]) * (t * t * 0.55 + t * 0.45);
    stream.push([x, y]);
  }
  stroke(stream, 21, hex("#d9b98c"), 0.9, 13);       // warm shadow edge
  stroke(stream.map(p => [p[0] - 3, p[1] - 2]), 15, MILK, 1, 9);
  stroke(stream.map(p => [p[0] - 6, p[1] - 3]), 5, hex("#ffffff"), 0.95, 3);
  // stray droplets flying off the wobble
  for (const [dx, dy, r] of [[-38, 66, 8], [30, 118, 7], [-30, 168, 6], [36, 196, 8], [-14, 236, 6]] as number[][])
    circ(tip[0] + dx + (land[0] - tip[0]) * (dy / 300), tip[1] + dy, r, MILK);
  // landing splash crown on the foam
  ell(land[0], land[1] + 8, 40, 15, 0, MILK);
  for (const [dx, dy] of [[-34, -14], [-12, -24], [14, -22], [34, -10]] as number[][])
    circ(land[0] + dx, land[1] + dy, 9, MILK);
})();

// ---------- counter props: croissant plate, beans, tiny cup ----------
(function props() {
  ell(150, 946, 128, 26, 0, hex("#3d2113"), 0.35);
  ell(150, 938, 122, 30, 0, INK); ell(150, 934, 114, 27, 0, hex("#e8dcc4"));
  ell(150, 932, 82, 18, 0, hex("#d8c8a8"));
  // croissant: overlapping golden segments in a crescent
  const seg: number[][] = [[86, 916, 30, 22, 0.7], [116, 898, 40, 30, 0.35], [152, 892, 46, 34, 0], [188, 900, 40, 30, -0.35], [216, 918, 30, 22, -0.7]];
  for (const [x, y, rx, ry, r] of seg) { ell(x, y, rx + 4, ry + 4, r, INK); ell(x, y, rx, ry, r, hex("#d98e3e")); ell(x - 6, y - 8, rx * 0.55, ry * 0.5, r, hex("#f2b25e"), 0.9); }
  for (const [x, y] of [[128, 896], [160, 888], [192, 898]] as number[][])
    arc(x, y, 16, 22, -0.4, 2.2, 5, hex("#a86424"), 0.8);
  // scattered coffee beans
  const beans: number[][] = [[330, 910], [382, 934], [430, 902], [470, 940], [300, 952], [520, 916], [96, 982], [452, 978], [560, 956], [268, 896]];
  for (const [x, y] of beans) {
    const r = rnd() * 3;
    ell(x, y, 17, 12, r, INK); ell(x, y, 14, 9.5, r, hex("#6b4026"));
    stroke([[x - Math.cos(r) * 11, y - Math.sin(r) * 11], [x + Math.cos(r) * 11, y + Math.sin(r) * 11]], 4, hex("#3d2113"));
    ell(x - 4, y - 4, 6, 3.5, r, hex("#96603a"), 0.9);
  }
  // tiny espresso cup left of owl, steam curl
  poly([[52, 796], [128, 796], [118, 846], [62, 846]], INK);
  poly([[58, 798], [122, 798], [114, 840], [66, 840]], TERRA);
  ell(90, 798, 32, 9, 0, hex("#e8dcc4")); ell(90, 799, 25, 6.5, 0, COFFEE);
  arc(134, 820, 17, 19, -1.2, 1.2, 9, TERRA);
  stroke([[66, 820], [114, 820]], 6, CREAM, 0.85);
})();

// steam curls (soft, clear of the heart)
(function steam() {
  const curl = (x: number, y: number, s: number, flip: number) => {
    const pts = bez([x, y], [x + 34 * flip * s, y - 52 * s], [x - 36 * flip * s, y - 104 * s], [x + 10 * flip * s, y - 158 * s], 44);
    stroke(pts, 17 * s, hex("#ffffff"), 0.34, 8 * s);
    stroke(pts, 8 * s, hex("#ffffff"), 0.4, 4 * s);
  };
  curl(512, 652, 0.8, 1);
  curl(902, 630, 0.85, -1);
  curl(90, 778, 0.55, 1);
  glow(366, 392, 300, hex("#ffce7a"), 0.16);   // warm light kiss on the hero
})();

// ---------- downsample, grain, vignette ----------
const out = new Uint8ClampedArray(S * S * 4);
for (let y = 0; y < S; y++) for (let x = 0; x < S; x++) {
  const o = (y * S + x) * 4;
  for (let ch = 0; ch < 3; ch++) {
    let sum = 0;
    for (let dy = 0; dy < SS; dy++) for (let dx = 0; dx < SS; dx++)
      sum += buf[((y * SS + dy) * W + x * SS + dx) * 4 + ch];
    out[o + ch] = sum / (SS * SS);
  }
  out[o + 3] = 255;
}
for (let y = 0; y < S; y++) for (let x = 0; x < S; x++) {
  const o = (y * S + x) * 4;
  const h = Math.sin((x >> 1) * 127.1 + (y >> 1) * 311.7) * 43758.5453;
  const grain = ((h - Math.floor(h)) - 0.5) * 5;
  const vig = 1 - 0.20 * Math.pow(Math.hypot(x / S - 0.5, y / S - 0.46) / 0.72, 2.4);
  for (let ch = 0; ch < 3; ch++) out[o + ch] = Math.max(0, Math.min(255, Math.round((out[o + ch] * vig + grain) / 2) * 2));
}

// ---------- PNG encoder ----------
const crcTable = new Int32Array(256);
for (let n = 0; n < 256; n++) { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1; crcTable[n] = c; }
function crc32(b: Buffer): number {
  let c = 0xffffffff;
  for (let i = 0; i < b.length; i++) c = crcTable[(c ^ b[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function chunk(type: string, data: Buffer): Buffer {
  const len = Buffer.alloc(4); len.writeUInt32BE(data.length);
  const body = Buffer.concat([Buffer.from(type, "ascii"), data]);
  const crc = Buffer.alloc(4); crc.writeUInt32BE(crc32(body));
  return Buffer.concat([len, body, crc]);
}
function encodePNG(): Buffer {
  const raw = Buffer.alloc(S * (1 + S * 4));
  const paeth = (a: number, b: number, c: number) => {
    const p = a + b - c, pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
    return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
  };
  for (let y = 0; y < S; y++) {
    const ro = y * (1 + S * 4);
    let bestF = 1, bestScore = Infinity;
    for (const f of [1, 2, 4]) {
      let score = 0;
      for (let x = 0; x < S * 4; x += 4) {
        const cur = out[y * S * 4 + x];
        const left = x >= 4 ? out[y * S * 4 + x - 4] : 0;
        const up = y > 0 ? out[(y - 1) * S * 4 + x] : 0;
        const ul = y > 0 && x >= 4 ? out[(y - 1) * S * 4 + x - 4] : 0;
        const pred = f === 1 ? left : f === 2 ? up : paeth(left, up, ul);
        const d = (cur - pred) & 0xff;
        score += d < 128 ? d : 256 - d;
      }
      if (score < bestScore) { bestScore = score; bestF = f; }
    }
    raw[ro] = bestF;
    for (let x = 0; x < S * 4; x++) {
      const cur = out[y * S * 4 + x];
      const left = x >= 4 ? out[y * S * 4 + x - 4] : 0;
      const up = y > 0 ? out[(y - 1) * S * 4 + x] : 0;
      const ul = y > 0 && x >= 4 ? out[(y - 1) * S * 4 + x - 4] : 0;
      const pred = bestF === 1 ? left : bestF === 2 ? up : paeth(left, up, ul);
      raw[ro + 1 + x] = (cur - pred) & 0xff;
    }
  }
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(S, 0); ihdr.writeUInt32BE(S, 4);
  ihdr[8] = 8; ihdr[9] = 6; // 8-bit RGBA
  return Buffer.concat([
    Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]),
    chunk("IHDR", ihdr),
    chunk("IDAT", deflateSync(raw, { level: 9 })),
    chunk("IEND", Buffer.alloc(0)),
  ]);
}

const png = encodePNG();
const outDir = process.env.OUTPUT_DIR || "/output";
try {
  mkdirSync(outDir, { recursive: true });
  writeFileSync(join(outDir, "entry.png"), png);
} catch {
  writeFileSync("entry.png", png);
}
