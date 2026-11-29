// Two-phase Rubik's cube solver (Kociemba's algorithm), searching six views of each cube (three axes, cube and
// inverse) for short solutions. All search is bounded by node counts, never by the clock, so every run is identical.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const FACES = 'URFDLB';
const NODE_BUDGET = 22_000_000; // total search nodes over the whole set
const STOP_AT = 14; // a solution this short scores full marks whatever the par
const FIRST_SHARE = 0.5; // of the budget spread evenly over the cubes before the longest answers get the rest
const ROUNDS = 100; // slices of the budget handed out after the first pass
// Which unfinished cube gets the next slice: the longest answer, then the one that has had the least work.
const priority = (t) => t.best * 1e12 - t.spent;

// ---------- facelet geometry (independent of the cubie tables; used for rotations and verification) ----------
// x to R, y to U, z to F. Facelet k = 9*face + 3*row + col.
const NORMAL = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
function faceletPos(k) {
  const f = (k / 9) | 0, r = ((k % 9) / 3) | 0, c = k % 3;
  switch (f) {
    case 0: return [c - 1, 1, r - 1];
    case 1: return [1, 1 - r, 1 - c];
    case 2: return [c - 1, 1 - r, 1];
    case 3: return [c - 1, -1, 1 - r];
    case 4: return [-1, 1 - r, c - 1];
    default: return [1 - c, 1 - r, -1];
  }
}
const keyOf = (p, n) => p.join(',') + '|' + n.join(',');
const FKEY = new Map();
for (let k = 0; k < 54; k++) FKEY.set(keyOf(faceletPos(k), NORMAL[(k / 9) | 0]), k);
const faceOfNormal = (n) => NORMAL.findIndex((v) => v[0] === n[0] && v[1] === n[1] && v[2] === n[2]);
// A rotation as a function on vectors -> the facelet permutation it induces (dest[k] = where facelet k goes).
function faceletMap(rot) {
  const dest = new Int32Array(54);
  for (let k = 0; k < 54; k++) dest[k] = FKEY.get(keyOf(rot(faceletPos(k)), rot(NORMAL[(k / 9) | 0])));
  return dest;
}
// Clockwise quarter turn of a face seen from outside: -90 degrees about its outward normal, its layer only.
const TURN = [];
for (let f = 0; f < 6; f++) {
  const a = NORMAL[f];
  const rot = (v) => {
    const d = a[0] * v[0] + a[1] * v[1] + a[2] * v[2];
    const cx = a[1] * v[2] - a[2] * v[1], cy = a[2] * v[0] - a[0] * v[2], cz = a[0] * v[1] - a[1] * v[0];
    return [-cx + a[0] * d, -cy + a[1] * d, -cz + a[2] * d];
  };
  const dest = new Int32Array(54);
  for (let k = 0; k < 54; k++) {
    const p = faceletPos(k), n = NORMAL[(k / 9) | 0];
    const onLayer = p[0] * a[0] + p[1] * a[1] + p[2] * a[2] === 1;
    dest[k] = onLayer ? FKEY.get(keyOf(rot(p), rot(n))) : k;
  }
  TURN.push(dest);
}
function faceletApply(s, moves) {
  let a = s.split('');
  for (const m of moves) {
    const f = (m / 3) | 0, q = (m % 3) + 1;
    for (let t = 0; t < q; t++) {
      const b = new Array(54);
      for (let k = 0; k < 54; k++) b[TURN[f][k]] = a[k];
      a = b;
    }
  }
  return a.join('');
}
const SOLVED_FACELETS = 'UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB';
// Whole-cube rotation about the URF-DBL diagonal taking U to R, R to F, F to U.
const ROT = (v) => [v[1], v[2], v[0]];
const ROT_DEST = faceletMap(ROT);
const ROT_FACE = NORMAL.map((n) => faceOfNormal(ROT(n))); // face f's centre moves to face ROT_FACE[f]
function rotateFacelets(s) {
  const b = new Array(54);
  for (let k = 0; k < 54; k++) b[ROT_DEST[k]] = FACES[ROT_FACE[FACES.indexOf(s[k])]];
  return b.join('');
}

// ---------- cubie level ----------
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
// cubie: Int8Array(40) = cp[0..7], co[8..15], ep[16..27], eo[28..39]
function fromFacelets(s) {
  const c = new Int8Array(40);
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (s[CORNER_FACELET[i][o]] !== 'U' && s[CORNER_FACELET[i][o]] !== 'D') o++;
    const c1 = s[CORNER_FACELET[i][(o + 1) % 3]], c2 = s[CORNER_FACELET[i][(o + 2) % 3]];
    const j = CORNER_COLOR.findIndex((n) => n[1] === c1 && n[2] === c2);
    c[i] = j; c[8 + i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    const j = EDGE_COLOR.findIndex((n) => (n[0] === a && n[1] === b) || (n[0] === b && n[1] === a));
    c[16 + i] = j; c[28 + i] = EDGE_COLOR[j][0] === a ? 0 : 1;
  }
  return c;
}
function toFacelets(c) {
  const s = SOLVED_FACELETS.split('');
  for (let i = 0; i < 8; i++) for (let k = 0; k < 3; k++) s[CORNER_FACELET[i][(k + c[8 + i]) % 3]] = CORNER_COLOR[c[i]][k];
  for (let i = 0; i < 12; i++) for (let k = 0; k < 2; k++) s[EDGE_FACELET[i][(k + c[28 + i]) % 2]] = EDGE_COLOR[c[16 + i]][k];
  return s.join('');
}
function mul(a, b) {
  const c = new Int8Array(40);
  for (let i = 0; i < 8; i++) { c[i] = a[b[i]]; c[8 + i] = (a[8 + b[i]] + b[8 + i]) % 3; }
  for (let i = 0; i < 12; i++) { c[16 + i] = a[16 + b[16 + i]]; c[28 + i] = (a[28 + b[16 + i]] + b[28 + i]) & 1; }
  return c;
}
function inverse(a) {
  const c = new Int8Array(40);
  for (let i = 0; i < 8; i++) { c[a[i]] = i; c[8 + a[i]] = (3 - a[8 + i]) % 3; }
  for (let i = 0; i < 12; i++) { c[16 + a[16 + i]] = i; c[28 + a[16 + i]] = a[28 + i]; }
  return c;
}
// The 18 move cubies, derived from the facelet turns (so both levels agree by construction).
const MOVE = [];
for (let m = 0; m < 18; m++) MOVE.push(fromFacelets(faceletApply(SOLVED_FACELETS, [m])));

// ---------- coordinates ----------
const twistOf = (c) => { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c[8 + i]; return t; };
const flipOf = (c) => { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + c[28 + i]; return t; };
const BINOM = [];
for (let n = 0; n < 13; n++) { BINOM.push([]); for (let k = 0; k < 13; k++) BINOM[n].push(k === 0 ? 1 : n === 0 ? 0 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]); }
const sliceOf = (c) => { let a = 0, x = 0; for (let j = 11; j >= 0; j--) if (c[16 + j] >= 8) { a += BINOM[11 - j][x + 1]; x++; } return a; };
function permIndex(c, off, n, base) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let k = 0;
    for (let j = i + 1; j < n; j++) if (c[off + j] < c[off + i]) k++;
    idx = idx * (n - i) + k;
  }
  return idx;
}
const cpermOf = (c) => permIndex(c, 0, 8);
const epermOf = (c) => permIndex(c, 16, 8);
const spermOf = (c) => permIndex(c, 24, 4);

const FACE_OF = new Int32Array([0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5]);
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
// Move table by exploring the coordinate space from the solved cube, keeping one representative cubie per value.
function moveTable(size, coord, moves) {
  const nm = moves.length;
  const t = new Int32Array(size * nm).fill(-1);
  const rep = new Array(size);
  rep[0] = new Int8Array(MOVE[0].length); for (let i = 0; i < 8; i++) rep[0][i] = i; for (let i = 0; i < 12; i++) rep[0][16 + i] = i;
  const queue = [0];
  for (let h = 0; h < queue.length; h++) {
    const x = queue[h];
    for (let k = 0; k < nm; k++) {
      const n = mul(rep[x], MOVE[moves[k]]);
      const y = coord(n);
      t[x * nm + k] = y;
      if (rep[y] === undefined) { rep[y] = n; queue.push(y); }
    }
  }
  return t;
}
const ALL = Array.from({ length: 18 }, (_, i) => i);
const TWM = moveTable(2187, twistOf, ALL);
const FLM = moveTable(2048, flipOf, ALL);
const SLM = moveTable(495, sliceOf, ALL);
const CPM = moveTable(40320, cpermOf, ALL);
const EPM = moveTable(40320, epermOf, P2MOVES);
const SPM = moveTable(24, spermOf, P2MOVES);

// Pruning table over a product coordinate a*nb+b, by breadth-first layers.
function pruneTable(na, nb, ma, mb, nm) {
  const size = na * nb, t = new Uint8Array(size).fill(255);
  t[0] = 0;
  let filled = 1, d = 0;
  while (filled < size) {
    let changed = 0;
    for (let i = 0; i < size; i++) {
      if (t[i] !== d) continue;
      const a = (i / nb) | 0, b = i - a * nb;
      for (let m = 0; m < nm; m++) {
        const j = ma[a * nm + m] * nb + mb[b * nm + m];
        if (t[j] === 255) { t[j] = d + 1; changed++; }
      }
    }
    if (changed === 0) break;
    filled += changed; d++;
  }
  return t;
}
const PTS = pruneTable(495, 2187, SLM, TWM, 18); // slice*2187 + twist
const PES = pruneTable(40320, 24, EPM, SPM, 10); // eperm*24 + sperm
function p2Cols(tab) { // the 18-move cperm table restricted to the phase-2 moves
  const t = new Int32Array(40320 * 10);
  for (let i = 0; i < 40320; i++) for (let k = 0; k < 10; k++) t[i * 10 + k] = tab[i * 18 + P2MOVES[k]];
  return t;
}
const CPM2 = p2Cols(CPM);
const PCS = pruneTable(40320, 24, CPM2, SPM, 10); // cperm*24 + sperm
const EPERM_OF_MOVE = MOVE.map((mv) => mv.slice(16, 28)); // edge position permutation of each move
// ---------- the 16 symmetries that keep the UD axis, and a phase-1 table reduced by them ----------
// Each symmetry is a signed permutation matrix fixing the y axis (reflections included); conjugating a cube by one
// keeps phase-1 distance, so one table entry serves a whole class of (flip, slice) values.
const SYMS = [];
for (const sy of [1, -1]) for (const sw of [0, 1]) for (const sx of [1, -1]) for (const sz of [1, -1])
  SYMS.push((v) => (sw ? [sx * v[2], sy * v[1], sz * v[0]] : [sx * v[0], sy * v[1], sz * v[2]]));
const SYM_INV = SYMS.map((g) => SYMS.findIndex((h) => [[1, 0, 0], [0, 1, 0], [0, 0, 1]].every((e) => h(g(e)).join() === e.join())));
function conjFacelets(s, dest, faceMap) {
  const b = new Array(54);
  for (let k = 0; k < 54; k++) b[dest[k]] = FACES[faceMap[FACES.indexOf(s[k])]];
  return b.join('');
}
const SYM_DEST = SYMS.map((g) => faceletMap(g));
const SYM_FACE = SYMS.map((g) => NORMAL.map((n) => faceOfNormal(g(n))));
// Edge-level action of each symmetry: piece at position i goes to POS[i] as piece PIECE[p], flipped by FLIP bits.
const SYM_EDGE = SYMS.map((g, s) => {
  const dest = SYM_DEST[s], fm = SYM_FACE[s];
  const pos = [], posSwap = [], piece = [], pieceSwap = [];
  for (let i = 0; i < 12; i++) {
    const a = dest[EDGE_FACELET[i][0]];
    const j = EDGE_FACELET.findIndex((e) => e[0] === a || e[1] === a);
    pos.push(j); posSwap.push(EDGE_FACELET[j][0] === a ? 0 : 1);
    const c0 = FACES[fm[FACES.indexOf(EDGE_COLOR[i][0])]], c1 = FACES[fm[FACES.indexOf(EDGE_COLOR[i][1])]];
    const q = EDGE_COLOR.findIndex((n) => (n[0] === c0 && n[1] === c1) || (n[0] === c1 && n[1] === c0));
    piece.push(q); pieceSwap.push(EDGE_COLOR[q][0] === c0 ? 0 : 1);
  }
  return { pos, posSwap, piece, pieceSwap };
});
function conjEdges(c, s) { // c: cubie Int8Array(40); returns a new cubie with only the edges conjugated
  const t = SYM_EDGE[s], o = new Int8Array(40);
  for (let i = 0; i < 12; i++) {
    const j = t.pos[i], p = c[16 + i];
    o[16 + j] = t.piece[p]; o[28 + j] = c[28 + i] ^ t.posSwap[i] ^ t.pieceSwap[p];
  }
  return o;
}
const SLICE_POS = new Array(495);
for (let a = 0; a < 12; a++) for (let b = a + 1; b < 12; b++) for (let c = b + 1; c < 12; c++) for (let d = c + 1; d < 12; d++) {
  const e = new Int8Array(40); let u = 0, k = 8;
  for (let i = 0; i < 12; i++) e[16 + i] = i === a || i === b || i === c || i === d ? k++ : u++;
  SLICE_POS[sliceOf(e)] = [a, b, c, d];
}
function fsCubie(raw) { // a cubie with this flip and slice
  const fl = raw & 2047, sl = raw >> 11, e = new Int8Array(40), P = SLICE_POS[sl];
  let u = 0, k = 8, par = 0;
  for (let i = 0; i < 12; i++) e[16 + i] = P.includes(i) ? k++ : u++;
  for (let i = 10; i >= 0; i--) { e[28 + i] = (fl >> (10 - i)) & 1; par ^= e[28 + i]; }
  e[39] = par;
  return e;
}
const NFS = 495 * 2048;
const FSCLS = new Int32Array(NFS).fill(-1); // class << 4 | the symmetry taking this value to its class's representative
const FSREP = [], FSSTAB = [];
for (let r = 0; r < NFS; r++) {
  if (FSCLS[r] !== -1) continue;
  const c = FSREP.length, cub = fsCubie(r);
  FSREP.push(r); let stab = 0;
  for (let s = 0; s < 16; s++) {
    const o = conjEdges(cub, s), y = sliceOf(o) * 2048 + flipOf(o);
    if (y === r) stab |= 1 << s;
    if (FSCLS[y] === -1) FSCLS[y] = (c << 4) | SYM_INV[s];
  }
  FSSTAB.push(stab);
}
const NCLS = FSREP.length;
{ // fold the flip-slice distance into the top byte, a cheap first test before the big table
  const PFS = pruneTable(495, 2048, SLM, FLM, 18);
  for (let i = 0; i < NFS; i++) FSCLS[i] |= PFS[i] << 24;
}
const TWC = new Int32Array(16 * 2187); // twist conjugated by each symmetry
for (let t = 0; t < 2187; t++) {
  const c = new Int8Array(40); let x = t, sum = 0;
  for (let i = 0; i < 8; i++) c[i] = i;
  for (let i = 0; i < 12; i++) c[16 + i] = i;
  for (let i = 6; i >= 0; i--) { c[8 + i] = x % 3; sum += x % 3; x = (x / 3) | 0; }
  c[15] = (3 - (sum % 3)) % 3;
  const f = toFacelets(c);
  for (let s = 0; s < 16; s++) TWC[s * 2187 + t] = twistOf(fromFacelets(conjFacelets(f, SYM_DEST[s], SYM_FACE[s])));
}
// Exact phase-1 distance up to P1DEPTH by breadth-first search over (class, twist), class by class so the writes stay
// in a few cache-resident blocks; anything unreached is deeper.
const P1DEPTH = 9;
const P1 = new Uint8Array(NCLS * 2187).fill(255);
{
  const T0 = Date.now();
  const CLSM = new Int32Array(NCLS * 18);
  for (let c = 0; c < NCLS; c++) {
    const r = FSREP[c], fl = r & 2047, sl = r >> 11;
    for (let m = 0; m < 18; m++) CLSM[c * 18 + m] = FSCLS[SLM[sl * 18 + m] * 2048 + FLM[fl * 18 + m]] & 0xffffff;
  }
  const TWMS = new Uint16Array(16 * 2187 * 18);
  for (let s = 0; s < 16; s++) for (let t = 0; t < 2187; t++) for (let m = 0; m < 18; m++) TWMS[(s * 2187 + t) * 18 + m] = TWC[s * 2187 + TWM[t * 18 + m]];
  const STABC = []; for (let c = 0; c < NCLS; c++) if (FSSTAB[c] !== 1) STABC.push(c);
  P1[0] = 0;
  for (let d = 0; d < P1DEPTH; d++) {
    for (let c = 0; c < NCLS; c++) {
      const base = c * 2187, c18 = c * 18;
      for (let tw = 0; tw < 2187; tw++) {
        if (P1[base + tw] !== d) continue;
        for (let m = 0; m < 18; m++) {
          const cs = CLSM[c18 + m];
          const j = (cs >> 4) * 2187 + TWMS[((cs & 15) * 2187 + tw) * 18 + m];
          if (P1[j] === 255) P1[j] = d + 1;
        }
      }
    }
    for (const c of STABC) {
      const st = FSSTAB[c], base = c * 2187;
      for (let tw = 0; tw < 2187; tw++) {
        if (P1[base + tw] !== d + 1) continue;
        for (let s = 1; s < 16; s++) if (st & (1 << s)) { const j = base + TWC[s * 2187 + tw]; if (P1[j] === 255) P1[j] = d + 1; }
      }
    }
  }
  for (let i = 0; i < P1.length; i++) if (P1[i] === 255) P1[i] = P1DEPTH + 1;
}

// ---------- search ----------
const OTHER_AXES_BELOW = P1DEPTH + 1; // the other axes can prune only while what is left is under their table's cap
// A move of a view, as seen by the same cube turned once (axis A) or twice (axis B) more about the URF corner.
const MOVE_A = Array.from({ length: 18 }, (_, m) => ROT_FACE[(m / 3) | 0] * 3 + (m % 3));
const MOVE_B = MOVE_A.map((m) => MOVE_A[m]);
let nodes = 0, cap = 0, aborted = false;
let best = 0, bestMoves = null;
let path = new Int32Array(40);
let curEp = null; // the view's initial edge permutation (12)
const ep = new Int8Array(12), ep2 = new Int8Array(12);

function h1(tw, fl, sl) {
  const cs = FSCLS[sl * 2048 + fl];
  return P1[((cs >> 4) & 0xfffff) * 2187 + TWC[(cs & 15) * 2187 + tw]];
}
// Phase 1 as an explicit-stack depth-first search of exactly d1 moves, so a task can pause on the node budget and
// later carry on from the very node it stopped at. Returns true when it paused.
function phase1(st, d1) {
  const TW = st.tw, FL = st.fl, SL = st.sl, CP = st.cp, MI = st.mi, LF = st.lf;
  const TA = st.ta, FA = st.fa, SA = st.sa, TB = st.tb, FB = st.fb, SB = st.sb;
  let k = st.k;
  while (k >= 0) {
    if (++nodes > cap) { aborted = true; st.k = k; return true; }
    if (k === d1) { // a phase-1 solution
      const m = k > 0 ? path[k - 1] : -1, f = (m / 3) | 0;
      if (k === 0 || (m % 3 !== 1 && f !== 0 && f !== 3)) {
        if (phase2start(CP[k], k, LF[k])) { st.k = k; return true; }
      }
      k--; continue;
    }
    const tw = TW[k], fl = FL[k], sl = SL[k], lastF = LF[k], togo = d1 - k;
    const tw18 = tw * 18, fl18 = fl * 18, sl18 = sl * 18;
    let m = MI[k], found = -1;
    for (; m < 18; m++) {
      const f = FACE_OF[m];
      if (f === lastF || f === lastF - 3) { m += 2; continue; }
      const ntw = TWM[tw18 + m], nsl = SLM[sl18 + m];
      if (PTS[nsl * 2187 + ntw] >= togo) continue;
      const nfl = FLM[fl18 + m], cs = FSCLS[nsl * 2048 + nfl];
      if (cs >>> 24 >= togo || P1[((cs >> 4) & 0xfffff) * 2187 + TWC[(cs & 15) * 2187 + ntw]] >= togo) continue;
      // The whole solution must also fit: the other two axes' phase-1 distances bound what is left of it.
      const rest = best - 2 - k;
      let ata = 0, afa = 0, asa = 0, atb = 0, afb = 0, asb = 0;
      if (rest < OTHER_AXES_BELOW) {
        const ma = MOVE_A[m];
        ata = TWM[TA[k] * 18 + ma]; asa = SLM[SA[k] * 18 + ma]; afa = FLM[FA[k] * 18 + ma];
        const ca = FSCLS[asa * 2048 + afa];
        if (ca >>> 24 > rest || P1[((ca >> 4) & 0xfffff) * 2187 + TWC[(ca & 15) * 2187 + ata]] > rest) continue;
        const mb = MOVE_B[m];
        atb = TWM[TB[k] * 18 + mb]; asb = SLM[SB[k] * 18 + mb]; afb = FLM[FB[k] * 18 + mb];
        const cb = FSCLS[asb * 2048 + afb];
        if (cb >>> 24 > rest || P1[((cb >> 4) & 0xfffff) * 2187 + TWC[(cb & 15) * 2187 + atb]] > rest) continue;
      } else {
        const ma = MOVE_A[m], mb = MOVE_B[m];
        ata = TWM[TA[k] * 18 + ma]; asa = SLM[SA[k] * 18 + ma]; afa = FLM[FA[k] * 18 + ma];
        atb = TWM[TB[k] * 18 + mb]; asb = SLM[SB[k] * 18 + mb]; afb = FLM[FB[k] * 18 + mb];
      }
      found = m;
      TW[k + 1] = ntw; FL[k + 1] = nfl; SL[k + 1] = nsl;
      TA[k + 1] = ata; FA[k + 1] = afa; SA[k + 1] = asa; TB[k + 1] = atb; FB[k + 1] = afb; SB[k + 1] = asb;
      break;
    }
    if (found < 0) { k--; continue; }
    MI[k] = found + 1; path[k] = found;
    CP[k + 1] = CPM[CP[k] * 18 + found]; LF[k + 1] = FACE_OF[found]; MI[k + 1] = 0;
    k++;
  }
  st.k = -1;
  return false;
}
function phase2start(cp, depth, lastF) {
  let limit = best - 1 - depth; if (limit > 13) limit = 13;
  if (limit < 0) return false;
  for (let i = 0; i < 12; i++) ep[i] = curEp[i];
  for (let d = 0; d < depth; d++) {
    const p = EPERM_OF_MOVE[path[d]];
    for (let i = 0; i < 12; i++) ep2[i] = ep[p[i]];
    for (let i = 0; i < 12; i++) ep[i] = ep2[i];
  }
  const e = permIndex(ep, 0, 8), s = permIndex(ep, 8, 4);
  let h = PCS[cp * 24 + s]; const h2 = PES[e * 24 + s]; if (h2 > h) h = h2;
  for (let d2 = h; d2 <= limit; d2++) {
    if (phase2(cp, e, s, d2, lastF, depth)) {
      if (aborted) return true;
      best = depth + d2; bestMoves = Array.from(path.subarray(0, best));
      return false;
    }
    if (aborted) return true;
  }
  return false;
}
function phase2(cp, e, s, togo, lastF, depth) {
  if (++nodes > cap) { aborted = true; return true; }
  if (togo === 0) return true; // the pruning tables say solved
  for (let k = 0; k < 10; k++) {
    const m = P2MOVES[k], f = (m / 3) | 0;
    if (f === lastF || f === lastF - 3) continue;
    const ncp = CPM2[cp * 10 + k], ne = EPM[e * 10 + k], ns = SPM[s * 10 + k];
    let h = PCS[ncp * 24 + ns]; const h2 = PES[ne * 24 + ns]; if (h2 > h) h = h2;
    if (h > togo - 1) continue;
    path[depth] = m;
    if (phase2(ncp, ne, ns, togo - 1, f, depth + 1)) return true;
  }
  return false;
}

// The views of a cube: an optional pre-move t (search t*X, then append t), rotation r (0..2), and the inverse.
const PRE = [-1];
function views(facelets) {
  const out = [], x = fromFacelets(facelets);
  for (const pre of PRE) {
    let s = pre < 0 ? facelets : toFacelets(mul(MOVE[pre], x));
    for (let r = 0; r < 3; r++) {
      const c = fromFacelets(s);
      out.push({ pre, r, inv: false, c }, { pre, r, inv: true, c: inverse(c) });
      s = rotateFacelets(s);
    }
  }
  return out;
}
const invMove = (m) => m - (m % 3) + (2 - (m % 3));
// Map a solution of a view back to moves on the original cube.
function unview(v, moves) {
  let ms = v.inv ? moves.slice().reverse().map(invMove) : moves.slice();
  for (let t = 0; t < v.r; t++) ms = ms.map((m) => ROT_FACE.indexOf((m / 3) | 0) * 3 + (m % 3));
  if (v.pre >= 0) ms.push(v.pre);
  return simplify(ms);
}
// Merge turns of one face that meet (across a turn of the opposite face, which commutes with them).
function simplify(ms) {
  const out = [];
  for (const m of ms) {
    const f = (m / 3) | 0, q = (m % 3) + 1;
    let at = out.length - 1;
    if (at >= 0 && ((out[at] / 3) | 0) !== f && ((out[at] / 3) | 0) % 3 === f % 3) at--;
    if (at >= 0 && ((out[at] / 3) | 0) === f) {
      const r = (((out[at] % 3) + 1 + q) % 4);
      if (r === 0) out.splice(at, 1); else out[at] = f * 3 + r - 1;
    } else out.push(m);
  }
  return out;
}

// A cube's search, resumable: it remembers the phase-1 depth and view it was in, and carries on from there.
function newTask(facelets) {
  const vs = views(facelets).map((v) => {
    const fa = rotateFacelets(toFacelets(v.c)), a = fromFacelets(fa), b = fromFacelets(rotateFacelets(fa));
    return { ...v, extra: v.pre < 0 ? 0 : 1, tw: twistOf(v.c), fl: flipOf(v.c), sl: sliceOf(v.c), cp: cpermOf(v.c), ep: v.c.slice(16, 28),
      ta: twistOf(a), fa: flipOf(a), sa: sliceOf(a), tb: twistOf(b), fb: flipOf(b), sb: sliceOf(b) };
  });
  const A = () => new Int32Array(32);
  const st = { k: -1, tw: A(), fl: A(), sl: A(), cp: A(), mi: A(), lf: A(), ta: A(), fa: A(), sa: A(), tb: A(), fb: A(), sb: A() };
  return { facelets, vs, d1: 0, vi: 0, best: 23, result: null, done: false, spent: 0, st, open: false, path: new Int32Array(40) };
}
function run(t, budget) {
  if (t.done) return;
  nodes = 0; cap = budget; aborted = false; path = t.path;
  for (; t.d1 < t.best; t.d1++, t.vi = 0) {
    for (; t.vi < t.vs.length; t.vi++) {
      const v = t.vs[t.vi], st = t.st;
      best = t.best - v.extra;
      if (t.d1 >= best || h1(v.tw, v.fl, v.sl) > t.d1) continue;
      curEp = v.ep;
      if (!t.open) { st.k = 0; st.tw[0] = v.tw; st.fl[0] = v.fl; st.sl[0] = v.sl; st.cp[0] = v.cp; st.mi[0] = 0; st.lf[0] = -1; st.ta[0] = v.ta; st.fa[0] = v.fa; st.sa[0] = v.sa; st.tb[0] = v.tb; st.fb[0] = v.fb; st.sb[0] = v.sb; t.open = true; }
      const before = best;
      const paused = phase1(st, t.d1);
      if (best < before) {
        const ms = unview(v, bestMoves);
        // never trust an answer that does not replay
        if (ms.length < t.best && faceletApply(t.facelets, ms) === SOLVED_FACELETS) { t.result = ms; t.best = ms.length; }
      }
      if (paused) { t.spent += nodes; return; }
      t.open = false;
      if (t.best <= STOP_AT) { t.done = true; t.spent += nodes; return; }
    }
  }
  t.done = true; t.spent += nodes;
}

const fmt = (ms) => ms.map((m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ');
const ids = readdirSync(IN).sort();
const tasks = ids.map((id) => newTask(readFileSync(join(IN, id, 'cube.txt'), 'utf8').trim()));
const n = Math.max(1, tasks.length);
// Pass 1: an even share each. Then rounds: each round gives a slice to the cube with the longest answer.
const FIRST = Math.floor((NODE_BUDGET * FIRST_SHARE) / n);
for (const t of tasks) run(t, FIRST);
let left = NODE_BUDGET - FIRST * n;
const SLICE = Math.floor(NODE_BUDGET / ROUNDS);
while (left >= SLICE) {
  let pick = null;
  for (const t of tasks) if (!t.done && (pick === null || priority(t) > priority(pick))) pick = t;
  if (pick === null) break;
  run(pick, SLICE);
  left -= SLICE;
}
for (const t of tasks) if (t.result === null) { t.best = 40; t.done = false; run(t, 50_000_000); } // must answer
tasks.forEach((t, i) => {
  mkdirSync(join(OUT, ids[i]), { recursive: true });
  writeFileSync(join(OUT, ids[i], 'solution.txt'), (t.result ? fmt(t.result) : '') + '\n');
});
