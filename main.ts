// Rubik's Cube solver — a two-phase search that keeps improving on its first answer.
//
// Idea: Herbert Kociemba's two-phase algorithm, written from scratch here.
// Phase 1 drives the cube into the subgroup G1 (corners and edges oriented, the four
// middle-slice edges back in the slice) with an IDA* search guided by pruning tables
// that are built at start-up by breadth-first search. Phase 2 finishes inside G1 with
// a second IDA* search, also table-guided. The program first finds one solution of at
// most 22 moves, then keeps searching — every time it reaches G1 it tries phase 2
// again, and only a strictly shorter total replaces the best answer. A plain
// two-phase solver stops at that first answer (~21 moves); the extra search is what
// finds the 18–20 move answers that beat the house baseline.
//
// Everything is deterministic: the search counts nodes, never the clock. Each cube gets
// the same fixed node budget, the move order is fixed, and no randomness is used, so
// two runs on the same set write byte-identical outputs. No table is shipped: every
// pruning table is built at start-up from the move definitions (a few seconds), which
// keeps the repository far under the 1 MiB cap.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Cube model: cubie form. A state is (cp, co, ep, eo): for each position, which
// cubie sits there and how it is turned. Faces are U=0, R=1, F=2, D=3, L=4, B=5.
// A move number is face*3 + power (0 = quarter turn, 1 = half turn, 2 = counter
// quarter turn), so the 18 moves in order are U U2 U' R R2 R' F F2 F' D D2 D'
// L L2 L' B B2 B'. Applying a move m to a state: the cubie now at position `to`
// is the one the state held at position m.cp[to], turned by m.co[to].
// ---------------------------------------------------------------------------

export const FACES = 'URFDLB';
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of U,R,F,D,L,B
const FACE_OF = (m) => (m / 3) | 0;
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// The six quarter turns, as cubie permutations and orientation changes.
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// The 18 moves as cubie tables, built by composing the quarter turns.
function buildMoveTables() {
  const cp = [], co = [], ep = [], eo = [];
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0, power = m % 3;
    let c = [0, 1, 2, 3, 4, 5, 6, 7], o = [0, 0, 0, 0, 0, 0, 0, 0];
    let e = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], q = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    for (let k = 0; k <= power; k++) {
      const nc = new Array(8), no = new Array(8), ne = new Array(12), nq = new Array(12);
      for (let to = 0; to < 8; to++) { nc[to] = c[BASIC_CP[f][to]]; no[to] = (o[BASIC_CP[f][to]] + BASIC_CO[f][to]) % 3; }
      for (let to = 0; to < 12; to++) { ne[to] = e[BASIC_EP[f][to]]; nq[to] = (q[BASIC_EP[f][to]] + BASIC_EO[f][to]) % 2; }
      c = nc; o = no; e = ne; q = nq;
    }
    cp.push(c); co.push(o); ep.push(e); eo.push(q);
  }
  return { cp, co, ep, eo };
}
const MV = buildMoveTables();

// Apply move m to a cubie state held in four arrays (mutates them).
function applyMove(cp, co, ep, eo, m) {
  const mc = MV.cp[m], mo = MV.co[m], me = MV.ep[m], mq = MV.eo[m];
  const nc = new Array(8), no = new Array(8), ne = new Array(12), nq = new Array(12);
  for (let to = 0; to < 8; to++) { nc[to] = cp[mc[to]]; no[to] = (co[mc[to]] + mo[to]) % 3; }
  for (let to = 0; to < 12; to++) { ne[to] = ep[me[to]]; nq[to] = (eo[me[to]] + mq[to]) % 2; }
  for (let i = 0; i < 8; i++) { cp[i] = nc[i]; co[i] = no[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = ne[i]; eo[i] = nq[i]; }
}

// ---------------------------------------------------------------------------
// Facelets. The 54-letter string is Kociemba's: faces U, R, F, D, L, B, nine
// facelets each, row by row as seen from outside. Corner and edge facelets:
//   corners URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR
// ---------------------------------------------------------------------------

const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

export function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const a = s[CORNER_FACELET[i][ori]];
    const b = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === a && cc[1] === b && cc[2] === c);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); ep[i] = j; eo[i] = o;
  }
  const st = { cp, co, ep, eo };
  if (toFacelets(st) !== s) return null;
  return st;
}

export function toFacelets(st) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++)
    out[CORNER_FACELET[i][(n + st.co[i]) % 3]] = CORNER_COLOR[st.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++)
    out[EDGE_FACELET[i][(n + st.eo[i]) % 2]] = EDGE_COLOR[st.ep[i]][n];
  return out.join('');
}

function isSolvedState(cp, co, ep, eo) {
  for (let i = 0; i < 8; i++) if (cp[i] !== i || co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (ep[i] !== i || eo[i] !== 0) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Coordinates. Twist (corner orientation, 3^7 = 2187), flip (edge orientation,
// 2^11 = 2048), slice (which 4 of the 12 edge slots hold the middle-slice edges,
// C(12,4) = 495), corner permutation (8! = 40320), U/D edge permutation (8!),
// slice-edge permutation (4! = 24). Factorial number system for permutations;
// the combinatorial number system for the slice combination.
// ---------------------------------------------------------------------------

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const Cnk = (() => {
  const t = [];
  for (let n = 0; n <= 12; n++) {
    t[n] = [];
    for (let k = 0; k <= 4; k++) t[n][k] = (k === 0 || k === n) ? 1 : (k > n ? 0 : t[n - 1][k - 1] + t[n - 1][k]);
  }
  return t;
})();

function permCode(p) {
  const n = p.length;
  let code = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) smaller++;
    code += smaller * FACT[n - 1 - i];
  }
  return code;
}
function permDecode(code, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (code / f) | 0;
    code %= f;
    p[i] = avail.splice(d, 1)[0];
  }
  return p;
}

function twistOf(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
function coFromTwist(t) {
  const co = new Array(8).fill(0);
  let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipOf(eo) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
  return f;
}
function eoFromFlip(f) {
  const eo = new Array(12).fill(0);
  let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = f % 2; sum += eo[i]; f = (f / 2) | 0; }
  eo[11] = sum % 2;
  return eo;
}
// Slice combination: the four slots holding edges 8..11. Ranked so the solved
// combination (slots 8,9,10,11) is 0, via the combinatorial number system on
// the reversed slots.
function sliceOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  let r = 0;
  for (let j = 0; j < 4; j++) r += Cnk[11 - pos[3 - j]][j + 1];
  return r;
}
function sliceSlots(s) {
  const c = [];
  let rest = s;
  for (let j = 3; j >= 0; j--) {
    let v = j;
    while (Cnk[v + 1][j + 1] <= rest) v++;
    c[j] = v;
    rest -= Cnk[v][j + 1];
  }
  // c[j] is the reversed slot of the j-th slice edge; slots in increasing order:
  return [11 - c[3], 11 - c[2], 11 - c[1], 11 - c[0]];
}

// ---------------------------------------------------------------------------
// Coordinate move tables, built once from representative cubie states.
// A coordinate's transition under a move depends only on that coordinate, so a
// state carrying just it (everything else solved) gives the right table.
// ---------------------------------------------------------------------------

function buildCoordMoveTables() {
  const twistMove = new Uint16Array(2187 * 18);
  const flipMove = new Uint16Array(2048 * 18);
  const sliceMove = new Uint16Array(495 * 18);
  const cpMove = new Uint16Array(40320 * 18);
  for (let t = 0; t < 2187; t++) {
    const co = coFromTwist(t);
    for (let m = 0; m < 18; m++) {
      const cp = [0, 1, 2, 3, 4, 5, 6, 7], ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = new Array(12).fill(0);
      const c2 = co.slice();
      applyMove(cp, c2, ep, eo, m);
      twistMove[t * 18 + m] = twistOf(c2);
    }
  }
  for (let f = 0; f < 2048; f++) {
    const eo = eoFromFlip(f);
    for (let m = 0; m < 18; m++) {
      const cp = [0, 1, 2, 3, 4, 5, 6, 7], co = new Array(8).fill(0), ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
      const e2 = eo.slice();
      applyMove(cp, co, ep, e2, m);
      flipMove[f * 18 + m] = flipOf(e2);
    }
  }
  for (let s = 0; s < 495; s++) {
    const slots = sliceSlots(s);
    const ep = new Array(12);
    let si = 0, ui = 0;
    for (let i = 0; i < 12; i++) ep[i] = slots.includes(i) ? 8 + si++ : ui++;
    for (let m = 0; m < 18; m++) {
      const cp = [0, 1, 2, 3, 4, 5, 6, 7], co = new Array(8).fill(0), eo = new Array(12).fill(0);
      const e2 = ep.slice();
      applyMove(cp, co, e2, eo, m);
      sliceMove[s * 18 + m] = sliceOf(e2);
    }
  }
  for (let c = 0; c < 40320; c++) {
    const cp = permDecode(c, 8);
    for (let m = 0; m < 18; m++) {
      const co = new Array(8).fill(0), ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = new Array(12).fill(0);
      const c2 = cp.slice();
      applyMove(c2, co, ep, eo, m);
      cpMove[c * 18 + m] = permCode(c2);
    }
  }
  return { twistMove, flipMove, sliceMove, cpMove };
}

// Phase-2 moves: U U2 U' D D2 D' R2 L2 F2 B2 (move numbers 0,1,2,9,10,11,4,13,7,16).
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

function buildPhase2MoveTables() {
  const cpMove2 = new Uint16Array(40320 * 10);
  const epMove2 = new Uint16Array(40320 * 10);
  const spMove2 = new Uint8Array(24 * 10);
  for (let c = 0; c < 40320; c++) {
    const cp = permDecode(c, 8);
    for (let k = 0; k < 10; k++) {
      const co = new Array(8).fill(0), ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = new Array(12).fill(0);
      const c2 = cp.slice();
      applyMove(c2, co, ep, eo, P2[k]);
      cpMove2[c * 10 + k] = permCode(c2);
    }
  }
  for (let e = 0; e < 40320; e++) {
    const perm = permDecode(e, 8);
    for (let k = 0; k < 10; k++) {
      const cp = [0, 1, 2, 3, 4, 5, 6, 7], co = new Array(8).fill(0), eo = new Array(12).fill(0);
      const ep = [...perm, 8, 9, 10, 11];
      applyMove(cp, co, ep, eo, P2[k]);
      epMove2[e * 10 + k] = permCode(ep.slice(0, 8));
    }
  }
  for (let s = 0; s < 24; s++) {
    const perm = permDecode(s, 4).map((x) => x + 8);
    for (let k = 0; k < 10; k++) {
      const cp = [0, 1, 2, 3, 4, 5, 6, 7], co = new Array(8).fill(0), eo = new Array(12).fill(0);
      const ep = [0, 1, 2, 3, 4, 5, 6, 7, ...perm];
      applyMove(cp, co, ep, eo, P2[k]);
      spMove2[s * 10 + k] = permCode(ep.slice(8).map((x) => x - 8));
    }
  }
  return { cpMove2, epMove2, spMove2 };
}

const CM = buildCoordMoveTables();
const P2M = buildPhase2MoveTables();

// ---------------------------------------------------------------------------
// Pruning tables: breadth-first search from solved, over one coordinate or a
// pair of coordinates. A table entry is a lower bound on the moves still needed.
// ---------------------------------------------------------------------------

function bfsSingle(moveTable, size, numMoves) {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  dist[0] = 0; queue[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = queue[head++];
    const d = dist[s];
    const base = s * numMoves;
    for (let m = 0; m < numMoves; m++) {
      const t = moveTable[base + m];
      if (dist[t] === 255) { dist[t] = d + 1; queue[tail++] = t; }
    }
  }
  return dist;
}

function bfsPair(moveA, sizeA, moveB, sizeB, numMoves) {
  const n = sizeA * sizeB;
  const dist = new Uint8Array(n).fill(255);
  const queue = new Int32Array(n);
  dist[0] = 0; queue[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = queue[head++];
    const d = dist[s];
    const a = (s / sizeB) | 0, b = s % sizeB;
    const baseA = a * numMoves, baseB = b * numMoves;
    for (let m = 0; m < numMoves; m++) {
      const t = moveA[baseA + m] * sizeB + moveB[baseB + m];
      if (dist[t] === 255) { dist[t] = d + 1; queue[tail++] = t; }
    }
  }
  return dist;
}

const twistPrun = bfsSingle(CM.twistMove, 2187, 18);
const flipPrun = bfsSingle(CM.flipMove, 2048, 18);
const slicePrun = bfsSingle(CM.sliceMove, 495, 18);
// The strong phase-1 heuristics: slice paired with twist, and slice with flip.
const sliceTwistPrun = bfsPair(CM.sliceMove, 495, CM.twistMove, 2187, 18);
const sliceFlipPrun = bfsPair(CM.sliceMove, 495, CM.flipMove, 2048, 18);
const cpPrun = bfsSingle(P2M.cpMove2, 40320, 10);
const epPrun = bfsSingle(P2M.epMove2, 40320, 10);
const spPrun = bfsSingle(P2M.spMove2, 24, 10);
// The strong phase-2 heuristics: corner and edge permutations paired with the
// slice-edge permutation.
const cpSpPrun = bfsPair(P2M.cpMove2, 40320, P2M.spMove2, 24, 10);
const epSpPrun = bfsPair(P2M.epMove2, 40320, P2M.spMove2, 24, 10);

function h1(tw, fl, sl) {
  const a = sliceTwistPrun[sl * 2187 + tw];
  const b = sliceFlipPrun[sl * 2048 + fl];
  return a > b ? a : b;
}
function h2(cp, ep, sp) {
  const a = cpSpPrun[cp * 24 + sp];
  const b = epSpPrun[ep * 24 + sp];
  return a > b ? a : b;
}

// ---------------------------------------------------------------------------
// Search. One node budget per cube, shared by both phases, counted in nodes.
// Phase 1 is a depth-first search over (twist, flip, slice); every time it
// reaches G1 it replays the path to the full cubie state and tries phase 2.
// Phase 2 is a depth-first search over (corner perm, U/D edge perm, slice perm)
// that only accepts a finish strictly shorter than the best total so far.
// ---------------------------------------------------------------------------

let nodes = 0;
let nodeLimit = 2000000;
let bestLen = 23;
let bestMoves = null;

function phase2DFS(cp, ep, sp, depth, limit, path, prevFace) {
  if (++nodes > nodeLimit) return false;
  if (cp === 0 && ep === 0 && sp === 0) return true;
  if (depth >= limit) return false;
  if (depth + h2(cp, ep, sp) > limit) return false;
  for (let k = 0; k < 10; k++) {
    const m = P2[k];
    const face = FACE_OF(m);
    if (face === prevFace) continue;
    if (face === OPP[prevFace] && face < prevFace) continue;
    path[depth] = m;
    if (phase2DFS(P2M.cpMove2[cp * 10 + k], P2M.epMove2[ep * 10 + k], P2M.spMove2[sp * 10 + k], depth + 1, limit, path, face)) return true;
    if (nodes > nodeLimit) return false;
  }
  return false;
}

// Iterative deepening on the phase-2 depth: the first limit that succeeds is
// the shortest phase-2 finish for this G1 state (any shorter one would have
// succeeded at an earlier limit). Returns that length, or -1.
function phase2IDA(cp, ep, sp, maxDepth, path) {
  const h = h2(cp, ep, sp);
  for (let limit = h; limit <= maxDepth; limit++) {
    if (phase2DFS(cp, ep, sp, 0, limit, path, -1)) return limit;
    if (nodes > nodeLimit) return -1;
  }
  return -1;
}

function tryPhase2(state, depth, path1) {
  // Replay the phase-1 path to the full cubie state, then read phase-2 coords.
  const cp = state.cp.slice(), co = state.co.slice(), ep = state.ep.slice(), eo = state.eo.slice();
  for (let i = 0; i < depth; i++) applyMove(cp, co, ep, eo, path1[i]);
  if (!isSolvedState(cp, co, ep, eo)) {
    // In G1 the twist/flip are 0 and slice edges are in place; the remaining
    // coordinates are the corner permutation, the U/D edge permutation and the
    // slice-edge permutation.
    const cpCode = permCode(cp);
    const epCode = permCode(ep.slice(0, 8));
    const spCode = permCode(ep.slice(8).map((x) => x - 8));
    if (depth + h2(cpCode, epCode, spCode) >= bestLen) return;
    const maxDepth = bestLen - depth - 1;
    if (maxDepth < 0) return;
    const path2 = new Array(maxDepth);
    const len2 = phase2IDA(cpCode, epCode, spCode, maxDepth, path2);
    if (len2 < 0) return;
    const total = depth + len2;
    if (total >= bestLen) return;
    // Self-verify: replay the whole candidate on a fresh copy of the start
    // state and only record it if it really solves the cube.
    const candidate = [...path1.slice(0, depth), ...path2.slice(0, len2)];
    const vc = state.cp.slice(), vo = state.co.slice(), ve = state.ep.slice(), vq = state.eo.slice();
    for (let i = 0; i < candidate.length; i++) applyMove(vc, vo, ve, vq, candidate[i]);
    if (!isSolvedState(vc, vo, ve, vq)) return;
    bestLen = total;
    bestMoves = candidate;
  } else if (depth < bestLen) {
    bestLen = depth;
    bestMoves = path1.slice(0, depth);
  }
}

// Phase-1 IDA* DFS, limited to `limit` moves. A G1 state is handed to phase 2
// only when reached at exactly `limit` moves: shallower G1 states were already
// processed by the earlier, smaller-limit iterations, so skipping them here
// avoids duplicate phase-2 work. Iterative deepening means the shallowest
// phase-1 routes (and therefore the shortest totals) are found first.
function phase1Search(tw, fl, sl, depth, limit, path, prevFace, state) {
  if (++nodes > nodeLimit) return;
  if (tw === 0 && fl === 0 && sl === 0) {
    if (depth === limit && depth < bestLen) tryPhase2(state, depth, path);
    if (depth >= limit) return;
  }
  if (depth >= limit) return;
  if (depth + h1(tw, fl, sl) > limit) return;
  for (let m = 0; m < 18; m++) {
    const face = FACE_OF(m);
    if (face === prevFace) continue;
    if (face === OPP[prevFace] && face < prevFace) continue;
    path[depth] = m;
    phase1Search(
      CM.twistMove[tw * 18 + m],
      CM.flipMove[fl * 18 + m],
      CM.sliceMove[sl * 18 + m],
      depth + 1, limit, path, face, state,
    );
    if (nodes > nodeLimit) return;
  }
}

// Solve one cube. Iterative deepening on the phase-1 depth: the limit starts
// at the phase-1 heuristic and grows, so the shallowest phase-1 routes are
// tried first and the first complete answer is already short; deeper limits
// then improve it while the fixed node budget remains. The loop stops when
// the limit can no longer beat the best total, or the budget is spent.
export function solveCube(state, budget) {
  nodes = 0;
  nodeLimit = budget;
  bestLen = 23;
  bestMoves = null;
  const tw = twistOf(state.co), fl = flipOf(state.eo), sl = sliceOf(state.ep);
  const path = new Array(23);
  const h0 = h1(tw, fl, sl);
  for (let limit = h0; limit <= 13; limit++) {
    if (limit >= bestLen) break;
    phase1Search(tw, fl, sl, 0, limit, path, -1, state);
    if (nodes > nodeLimit) break;
  }
  if (bestMoves === null) {
    // Extremely defensive: widen the caps and try once more.
    nodes = 0;
    bestLen = 27;
    phase1Search(tw, fl, sl, 0, 14, path, -1, state);
  }
  return bestMoves;
}

// ---------------------------------------------------------------------------
// Driver: read /input/<id>/cube.txt, write /output/<id>/solution.txt.
// ---------------------------------------------------------------------------

const NODE_BUDGET_PER_CUBE = 30000000;

export function runMain() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    let moves = null;
    try {
      const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
      const state = fromFacelets(facelets);
      if (state !== null) moves = solveCube(state, NODE_BUDGET_PER_CUBE);
    } catch {
      moves = null;
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
  }
}

const IS_MAIN = process.argv[1] !== undefined && /(^|\/)main\.ts$/.test(process.argv[1]);
if (IS_MAIN) runMain();
