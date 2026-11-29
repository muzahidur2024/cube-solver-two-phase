// Two-phase Rubik's cube solver (Kociemba's algorithm), searching six views of each cube (three axes, cube and
// inverse) for short solutions. All search is bounded by node counts, never by the clock, so every run is identical.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const FACES = 'URFDLB';
const NODE_BUDGET = 60_000_000; // total search nodes over the whole set
const STOP_AT = 14; // a solution this short scores full marks whatever the par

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
const PFS = pruneTable(495, 2048, SLM, FLM, 18); // slice*2048 + flip
const PTF = pruneTable(2187, 2048, TWM, FLM, 18); // twist*2048 + flip
const PES = pruneTable(40320, 24, EPM, SPM, 10); // eperm*24 + sperm
function p2Cols(tab) { // the 18-move cperm table restricted to the phase-2 moves
  const t = new Int32Array(40320 * 10);
  for (let i = 0; i < 40320; i++) for (let k = 0; k < 10; k++) t[i * 10 + k] = tab[i * 18 + P2MOVES[k]];
  return t;
}
const CPM2 = p2Cols(CPM);
const PCS = pruneTable(40320, 24, CPM2, SPM, 10); // cperm*24 + sperm
const EPERM_OF_MOVE = MOVE.map((mv) => mv.slice(16, 28)); // edge position permutation of each move
// ---------- search ----------
let nodes = 0, cap = 0, aborted = false;
let best = 0, bestMoves = null;
const path = new Int32Array(40);
let curEp = null; // the view's initial edge permutation (12)
const ep = new Int8Array(12), ep2 = new Int8Array(12);

function h1(tw, fl, sl) {
  let h = PTS[sl * 2187 + tw]; const b = PFS[sl * 2048 + fl]; if (b > h) h = b; const c = PTF[tw * 2048 + fl]; return c > h ? c : h;
}
function phase1(tw, fl, sl, cp, togo, lastF, depth) {
  if (++nodes > cap) { aborted = true; return true; }
  if (togo === 0) {
    if (depth > 0) { const m = path[depth - 1], f = (m / 3) | 0; if (m % 3 === 1 || f === 0 || f === 3) return false; }
    return phase2start(cp, depth, lastF);
  }
  const tw18 = tw * 18, fl18 = fl * 18, sl18 = sl * 18;
  for (let m = 0; m < 18; m++) {
    const f = FACE_OF[m];
    if (f === lastF || f === lastF - 3) { m += 2; continue; }
    {
      const ntw = TWM[tw18 + m], nsl = SLM[sl18 + m];
      if (PTS[nsl * 2187 + ntw] >= togo) continue;
      const nfl = FLM[fl18 + m];
      if (PFS[nsl * 2048 + nfl] >= togo || PTF[ntw * 2048 + nfl] >= togo) continue;
      path[depth] = m;
      if (phase1(ntw, nfl, nsl, CPM[cp * 18 + m], togo - 1, f, depth + 1)) return true;
    }
  }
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

// The six views of a cube: rotation r (0..2) applied r times, then optionally inverted.
function views(facelets) {
  const out = [];
  let s = facelets;
  for (let r = 0; r < 3; r++) {
    const c = fromFacelets(s);
    out.push({ r, inv: false, c }, { r, inv: true, c: inverse(c) });
    s = rotateFacelets(s);
  }
  return out;
}
const invMove = (m) => m - (m % 3) + (2 - (m % 3));
// Map a solution of a view back to moves on the original cube.
function unview(v, moves) {
  let ms = v.inv ? moves.slice().reverse().map(invMove) : moves.slice();
  for (let t = 0; t < v.r; t++) ms = ms.map((m) => ROT_FACE.indexOf((m / 3) | 0) * 3 + (m % 3));
  return ms;
}

function solve(facelets, budget) {
  const vs = views(facelets).map((v) => ({ ...v, tw: twistOf(v.c), fl: flipOf(v.c), sl: sliceOf(v.c), cp: cpermOf(v.c), ep: v.c.slice(16, 28) }));
  nodes = 0; cap = budget; aborted = false; best = 23; bestMoves = null;
  let result = null;
  for (let d1 = 0; d1 < best && !aborted; d1++) {
    for (const v of vs) {
      if (h1(v.tw, v.fl, v.sl) > d1) continue;
      curEp = v.ep;
      const before = best;
      phase1(v.tw, v.fl, v.sl, v.cp, d1, -1, 0);
      if (best < before) {
        const ms = unview(v, bestMoves);
        if (faceletApply(facelets, ms) === SOLVED_FACELETS) result = ms;
        else best = before; // never trust an answer that does not replay
      }
      if (aborted || best <= STOP_AT) break;
    }
    if (best <= STOP_AT) break;
  }
  return { moves: result, nodes };
}

const fmt = (ms) => ms.map((m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ');
const ids = readdirSync(IN).sort();
const per = Math.floor(NODE_BUDGET / Math.max(1, ids.length));
for (const id of ids) {
  const s = readFileSync(join(IN, id, 'cube.txt'), 'utf8').trim();
  let r = solve(s, per);
  if (r.moves === null) r = solve(s, per * 4);
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), (r.moves ? fmt(r.moves) : '') + '\n');
}
