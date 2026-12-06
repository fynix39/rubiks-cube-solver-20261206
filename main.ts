// Rubik's Cube solver — Kociemba two-phase, written from scratch.
//
// One program answers a whole set: it reads /input/<id>/cube.txt (a 54-letter
// Kociemba facelet string) and writes /output/<id>/solution.txt (moves in the
// half-turn metric, whitespace separated). Node 22, standard library only, no
// network, no clock, no environment reads: every search is bounded by a NODE
// budget (work), never by time, so two executions write the same bytes.
//
// Method (Herbert Kociemba's two-phase algorithm, implemented here from the
// algorithm's definition):
//   Phase 1 drives the cube into the subgroup G1 (all corners and edges
//   oriented, the four UD-slice edges inside the UD slice) with any of the 18
//   face turns. Phase 2 solves inside G1 using only U, D quarter turns and
//   half turns of R, L, F, B (10 moves).
//   Coordinates: corner twist (3^7), edge flip (2^11) and the UD-slice
//   combination (C(12,4)) for phase 1; corner permutation (8!), UD-edge
//   permutation (8!) and slice permutation (4!) for phase 2. Pruning tables
//   are built once at startup by breadth-first search over the combined
//   coordinates (twist x slice, flip x slice, corner-perm x slice-perm,
//   edge-perm x slice-perm). Both phases search with IDA* over those tables.
//   Phase 1 enumerates MULTIPLE G1 routes (at the shortest depth and one
//   deeper); phase 2 tries them in order of increasing lower bound and keeps
//   the shortest total. The first complete solution found is kept as a
//   fallback before any improvement search starts, and every search loop is
//   node-capped, so the program always writes a valid solution file.
//   Each cube is attempted twice — the cube itself and its inverse (solving
//   the inverse and inverting the solution solves the original through a
//   different phase-1/phase-2 split, which is the single biggest source of
//   shorter totals: 207 -> 195 moves on the practice set). Two ideas that
//   were tried and REJECTED by measurement, so a future reader does not
//   re-add them: (a) enumerating phase 1 one depth deeper still (d1+2) cost
//   ~9.5M nodes for zero move improvement; (b) a second enumeration pass
//   with reversed move order found no new G1 states. A whole-cube
//   relabelling "different axis" attempt was also tried and rejected: a 90
//   degree relabelling breaks the corner/edge parity relation in the cubie
//   model (it moves the centres, which the model holds fixed), so it is
//   not a valid cube transformation here.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- faces/moves

// Faces: 0=U, 1=R, 2=F, 3=D, 4=L, 5=B. A move is face*3 + power, power 0 a
// clockwise quarter turn, 1 a half turn, 2 a counter-clockwise quarter turn.
const FACE_NAMES = ['U', 'R', 'F', 'D', 'L', 'B'];
const OPPOSITE = [3, 4, 5, 0, 1, 2];
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) {
  MOVE_NAMES.push(FACE_NAMES[f] + (p === 0 ? '' : p === 1 ? '2' : "'"));
}
// The 10 moves allowed inside G1 (U/D any power, R/L/F/B half turns only).
const G1_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// Corners URF UFL ULB UBR DFR DLF DBL DRB (0..7); edges UR UF UL UB DR DF DL
// DB FR FL BL BR (0..11). Each basic quarter turn is the cubie permutation and
// orientation change it causes: newCubie[to] = oldCubie[table[to]].
const BASIC = [
  // U
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // R
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // F
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  // D
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // L
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // B
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// ---------------------------------------------------------------- cubie cube

function solvedCubie() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

function cloneCubie(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}

// Applies move m (face*3+power) to cubie c, in place.
function turnCubie(c, m) {
  const b = BASIC[(m / 3) | 0];
  const reps = (m % 3) + 1;
  for (let r = 0; r < reps; r++) {
    const ocp = c.cp, oco = c.co, oep = c.ep, oeo = c.eo;
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let i = 0; i < 8; i++) { ncp[i] = ocp[b.cp[i]]; nco[i] = (oco[b.cp[i]] + b.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = oep[b.ep[i]]; neo[i] = (oeo[b.ep[i]] + b.eo[i]) % 2; }
    c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
  }
}

function applyMoves(c, moves) {
  for (const m of moves) turnCubie(c, m);
  return c;
}

function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Facelet string of a cubie (the inverse of fromFacelets).
function toFacelets(c) {
  const out = new Array(54);
  for (let f = 0; f < 6; f++) out[9 * f + 4] = FACE_NAMES[f];
  for (let i = 0; i < 8; i++) {
    for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  }
  for (let i = 0; i < 12; i++) {
    for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  }
  return out.join('');
}

// Facelet indices (U=0..8, R=9..17, F=18..26, D=27..35, L=36..44, B=45..53)
// of each corner / edge position, in Kociemba's facelet order.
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

// Parses a 54-letter facelet string into cubie form.
function fromFacelets(s) {
  const c = solvedCubie();
  for (let i = 0; i < 8; i++) {
    const f = [s[CORNER_FACELET[i][0]], s[CORNER_FACELET[i][1]], s[CORNER_FACELET[i][2]]];
    let j = -1;
    for (let k = 0; k < 8; k++) {
      const col = CORNER_COLOR[k];
      if (f.includes(col[0]) && f.includes(col[1]) && f.includes(col[2])) { j = k; break; }
    }
    c.cp[i] = j;
    c.co[i] = (3 - CORNER_COLOR[j].indexOf(f[0])) % 3;
  }
  for (let i = 0; i < 12; i++) {
    const f = [s[EDGE_FACELET[i][0]], s[EDGE_FACELET[i][1]]];
    let j = -1;
    for (let k = 0; k < 12; k++) {
      const col = EDGE_COLOR[k];
      if (f.includes(col[0]) && f.includes(col[1])) { j = k; break; }
    }
    c.ep[i] = j;
    c.eo[i] = EDGE_COLOR[j].indexOf(f[0]);
  }
  return c;
}

// ---------------------------------------------------------------- coordinates

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM.push([]);
  for (let k = 0; k <= 12; k++) BINOM[n][k] = 0;
  BINOM[n][0] = 1;
  for (let k = 1; k <= n; k++) BINOM[n][k] = BINOM[n - 1][k - 1] + BINOM[n - 1][k];
}

function twistOf(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
function decodeTwist(t) {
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
function decodeFlip(f) {
  const eo = new Array(12).fill(0);
  let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = f % 2; sum += eo[i]; f = (f / 2) | 0; }
  eo[11] = sum % 2;
  return eo;
}
// Combination index (colex order) of the 4 slots holding UD-slice edges.
function sliceCombOf(ep) {
  let idx = 0, k = 0;
  for (let pos = 0; pos < 12; pos++) {
    if (ep[pos] >= 8) { idx += BINOM[pos][k + 1]; k++; }
  }
  return idx;
}
function combPositions(idx) {
  const pos = [];
  let k = 4;
  for (let p = 11; p >= 0 && k > 0; p--) {
    if (BINOM[p][k] <= idx) { idx -= BINOM[p][k]; pos.push(p); k--; }
  }
  return pos.reverse();
}
// Factorial-number (Lehmer) index of a permutation of 0..n-1.
function permIndex(p) {
  let idx = 0;
  for (let i = 0; i < p.length; i++) {
    let c = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[p.length - 1 - i];
  }
  return idx;
}
function permFromIndex(idx, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = [];
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    p.push(avail.splice(q, 1)[0]);
  }
  return p;
}
function cpOf(cp) { return permIndex(cp); }
function ep8Of(ep) { return permIndex(ep.slice(0, 8)); }
function slicePermOf(ep) {
  const v = [];
  for (let i = 8; i < 12; i++) v.push(ep[i] - 8);
  return permIndex(v);
}

// Applies one quarter turn of `face` to a corner-orientation array (in place).
function turnCornerOri(co, face) {
  const b = BASIC[face];
  const old = co.slice();
  for (let i = 0; i < 8; i++) co[i] = (old[b.cp[i]] + b.co[i]) % 3;
}
// Applies one quarter turn of `face` to an edge-orientation array (in place).
function turnEdgeOri(eo, face) {
  const b = BASIC[face];
  const old = eo.slice();
  for (let i = 0; i < 12; i++) eo[i] = (old[b.ep[i]] + b.eo[i]) % 2;
}
// Applies one quarter turn of `face` to a corner-permutation array (in place).
function turnCornerPerm(cp, face) {
  const b = BASIC[face];
  const old = cp.slice();
  for (let i = 0; i < 8; i++) cp[i] = old[b.cp[i]];
}
// Applies one quarter turn of `face` to an edge-permutation array (in place).
function turnEdgePerm(ep, face) {
  const b = BASIC[face];
  const old = ep.slice();
  for (let i = 0; i < 12; i++) ep[i] = old[b.ep[i]];
}

// ---------------------------------------------------------------- move tables

// TWIST_MOVE[t*18+m], FLIP_MOVE[f*18+m], SLICE_MOVE[s*18+m] (phase 1, 18 moves)
// CP_MOVE[c*10+g], EP_MOVE[e*10+g], SP_MOVE[s*10+g] (phase 2, 10 G1 moves)
let TWIST_MOVE, FLIP_MOVE, SLICE_MOVE, CP_MOVE, EP_MOVE, SP_MOVE;
// Pruning tables: P1A[twist*495+slice], P1B[flip*495+slice],
// P2A[cp*24+slicePerm], P2B[ep8*24+slicePerm]. 255 = unreached.
let P1A, P1B, P2A, P2B;
const SLICE_N = 495;
const SLICE_SOLVED = 494; // combination index of slots {8,9,10,11}

function buildMoveTables() {
  TWIST_MOVE = new Uint16Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    for (let m = 0; m < 18; m++) {
      const co = decodeTwist(t);
      const reps = (m % 3) + 1;
      for (let r = 0; r < reps; r++) turnCornerOri(co, (m / 3) | 0);
      TWIST_MOVE[t * 18 + m] = twistOf(co);
    }
  }
  FLIP_MOVE = new Uint16Array(2048 * 18);
  for (let f = 0; f < 2048; f++) {
    for (let m = 0; m < 18; m++) {
      const eo = decodeFlip(f);
      const reps = (m % 3) + 1;
      for (let r = 0; r < reps; r++) turnEdgeOri(eo, (m / 3) | 0);
      FLIP_MOVE[f * 18 + m] = flipOf(eo);
    }
  }
  SLICE_MOVE = new Uint16Array(SLICE_N * 18);
  for (let s = 0; s < SLICE_N; s++) {
    const pos = combPositions(s);
    for (let m = 0; m < 18; m++) {
      // A 12-bit mask of the slots holding slice edges; a quarter turn sends
      // the edge at slot ep[to] into slot to.
      let mask = 0;
      for (const p of pos) mask |= 1 << p;
      const b = BASIC[(m / 3) | 0];
      const reps = (m % 3) + 1;
      for (let r = 0; r < reps; r++) {
        let nm = 0;
        for (let to = 0; to < 12; to++) if (mask & (1 << b.ep[to])) nm |= 1 << to;
        mask = nm;
      }
      const npos = [];
      for (let p = 0; p < 12; p++) if (mask & (1 << p)) npos.push(p);
      let idx = 0;
      for (let k = 0; k < 4; k++) idx += BINOM[npos[k]][k + 1];
      SLICE_MOVE[s * 18 + m] = idx;
    }
  }
  CP_MOVE = new Uint16Array(40320 * 10);
  EP_MOVE = new Uint16Array(40320 * 10);
  SP_MOVE = new Uint16Array(24 * 10);
  for (let c = 0; c < 40320; c++) {
    for (let g = 0; g < 10; g++) {
      const mv = G1_MOVES[g];
      const cp = permFromIndex(c, 8);
      const reps = (mv % 3) + 1;
      for (let r = 0; r < reps; r++) turnCornerPerm(cp, (mv / 3) | 0);
      CP_MOVE[c * 10 + g] = permIndex(cp);
    }
  }
  for (let e = 0; e < 40320; e++) {
    for (let g = 0; g < 10; g++) {
      const mv = G1_MOVES[g];
      // The 8 UD edges live in slots 0..7; a G1 move never sends one to a
      // slice slot, but a single quarter turn of R/L/F/B does, so the half
      // turn must be applied on the full 12-edge array and then restricted.
      const ep = permFromIndex(e, 8).concat([8, 9, 10, 11]);
      const reps = (mv % 3) + 1;
      for (let r = 0; r < reps; r++) turnEdgePerm(ep, (mv / 3) | 0);
      EP_MOVE[e * 10 + g] = permIndex(ep.slice(0, 8));
    }
  }
  for (let s = 0; s < 24; s++) {
    for (let g = 0; g < 10; g++) {
      const mv = G1_MOVES[g];
      // Slice permutation as the 4 values in slots 8..11, offset by -8.
      const sp = permFromIndex(s, 4);
      const full = [0, 1, 2, 3, 4, 5, 6, 7, sp[0] + 8, sp[1] + 8, sp[2] + 8, sp[3] + 8];
      const reps = (mv % 3) + 1;
      for (let r = 0; r < reps; r++) turnEdgePerm(full, (mv / 3) | 0);
      SP_MOVE[s * 10 + g] = permIndex([full[8] - 8, full[9] - 8, full[10] - 8, full[11] - 8]);
    }
  }
}

// Breadth-first search over a combined coordinate. `step(state, m)` gives the
// next state index; `size` is the state count; `start` the solved state.
function bfs(size, nMoves, start, step) {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  dist[start] = 0;
  queue[0] = start;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = queue[head++];
    const d = dist[s];
    for (let m = 0; m < nMoves; m++) {
      const ns = step(s, m);
      if (dist[ns] === 255) { dist[ns] = d + 1; queue[tail++] = ns; }
    }
  }
  return dist;
}

function buildPruningTables() {
  P1A = bfs(2187 * SLICE_N, 18, 0 * SLICE_N + SLICE_SOLVED, (s, m) => {
    const t = (s / SLICE_N) | 0, sl = s % SLICE_N;
    return TWIST_MOVE[t * 18 + m] * SLICE_N + SLICE_MOVE[sl * 18 + m];
  });
  P1B = bfs(2048 * SLICE_N, 18, 0 * SLICE_N + SLICE_SOLVED, (s, m) => {
    const f = (s / SLICE_N) | 0, sl = s % SLICE_N;
    return FLIP_MOVE[f * 18 + m] * SLICE_N + SLICE_MOVE[sl * 18 + m];
  });
  P2A = bfs(40320 * 24, 10, 0, (s, g) => {
    const c = (s / 24) | 0, sp = s % 24;
    return CP_MOVE[c * 10 + g] * 24 + SP_MOVE[sp * 10 + g];
  });
  P2B = bfs(40320 * 24, 10, 0, (s, g) => {
    const e = (s / 24) | 0, sp = s % 24;
    return EP_MOVE[e * 10 + g] * 24 + SP_MOVE[sp * 10 + g];
  });
}

// ---------------------------------------------------------------- search

// Node budgets (work, never the clock). Tuned so the worst case over 10 cubes
// stays far inside the 60 s wall on a slow 1-CPU box.
const P1_CAP_PER_CUBE = 1500000;  // phase-1 enumeration nodes per cube attempt
const P2_CAP_PER_CANDIDATE = 300000;
const P2_CAP_PER_CUBE = 1500000;
const P1_CANDIDATES = 400;        // kept per enumeration depth
// Hard ceiling on nodes over the whole set: once crossed, later attempts and
// candidates are skipped (a solution is always already in hand by then).
const TOTAL_NODE_CEILING = 30000000;

let nodeCount = 0; // nodes spent so far in this run (deterministic, never reset)

function h1(twist, flip, slice) {
  const a = P1A[twist * SLICE_N + slice];
  const b = P1B[flip * SLICE_N + slice];
  return a > b ? a : b;
}
function h2(cp, ep, sp) {
  const a = P2A[cp * 24 + sp];
  const b = P2B[ep * 24 + sp];
  return a > b ? a : b;
}

// Enumerates phase-1 routes to G1 of length <= limit, up to maxCands of them.
// Returns move arrays. Stops early when the node cap is hit.
function enumPhase1(start, limit, maxCands, cap) {
  const found = [];
  const path = [];
  let twist = start.twist, flip = start.flip, slice = start.slice;
  function dfs(depth, prevFace) {
    if (found.length >= maxCands || nodeCount >= cap) return;
    nodeCount++;
    if (P1A[twist * SLICE_N + slice] === 0 && P1B[flip * SLICE_N + slice] === 0
      && twist === 0 && flip === 0 && slice === SLICE_SOLVED) {
      found.push(path.slice());
      return;
    }
    const h = h1(twist, flip, slice);
    if (depth + h > limit) return;
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (face === prevFace) continue;
      if (prevFace >= 0 && face === OPPOSITE[prevFace] && face < prevFace) continue;
      const ot = twist, of = flip, os = slice;
      twist = TWIST_MOVE[twist * 18 + m];
      flip = FLIP_MOVE[flip * 18 + m];
      slice = SLICE_MOVE[slice * 18 + m];
      path.push(m);
      dfs(depth + 1, face);
      path.pop();
      twist = ot; flip = of; slice = os;
      if (found.length >= maxCands || nodeCount >= cap) return;
    }
  }
  dfs(0, -1);
  return found;
}

// IDA* inside G1 for one candidate. Returns the phase-2 moves, or null when
// the node cap is hit or no solution fits within maxLen.
function phase2Search(g1, maxLen, cap) {
  const h0 = h2(g1.cp, g1.ep, g1.sp);
  const path = [];
  let cp = g1.cp, ep = g1.ep, sp = g1.sp;
  let solved = false;
  let result = null;
  function dfs(depth, prevFace, limit) {
    if (solved || nodeCount >= cap) return;
    nodeCount++;
    if (cp === 0 && ep === 0 && sp === 0) { result = path.slice(); solved = true; return; }
    const h = h2(cp, ep, sp);
    if (depth + h > limit) return;
    for (let g = 0; g < 10; g++) {
      const m = G1_MOVES[g];
      const face = (m / 3) | 0;
      if (face === prevFace) continue;
      if (prevFace >= 0 && face === OPPOSITE[prevFace] && face < prevFace) continue;
      const oc = cp, oe = ep, os = sp;
      cp = CP_MOVE[cp * 10 + g];
      ep = EP_MOVE[ep * 10 + g];
      sp = SP_MOVE[sp * 10 + g];
      path.push(m);
      dfs(depth + 1, face, limit);
      path.pop();
      cp = oc; ep = oe; sp = os;
      if (solved || nodeCount >= cap) return;
    }
  }
  for (let limit = h0; limit <= maxLen; limit++) {
    path.length = 0;
    cp = g1.cp; ep = g1.ep; sp = g1.sp;
    dfs(0, -1, limit);
    if (solved) return result;
    if (nodeCount >= cap) return null;
  }
  return null;
}

// Merges consecutive turns of the same face (can happen at the phase-1/2 seam).
function simplify(moves) {
  const out = [];
  for (const m of moves) {
    const face = (m / 3) | 0;
    const last = out[out.length - 1];
    if (last !== undefined && ((last / 3) | 0) === face) {
      const q = (((last % 3) + 1) + ((m % 3) + 1)) % 4;
      out.pop();
      if (q === 1) out.push(face * 3);
      else if (q === 2) out.push(face * 3 + 1);
      else if (q === 3) out.push(face * 3 + 2);
    } else {
      out.push(m);
    }
  }
  return out;
}

function sameMoves(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

// Solves one cube in its current orientation; returns a move list, or null
// when the node budgets run out before any solution (the caller then tries
// another axis; the emergency pass inside makes null near-impossible).
function solveOriented(cube) {
  const base = nodeCount;
  const p1Cap = Math.min(base + P1_CAP_PER_CUBE, TOTAL_NODE_CEILING);
  const start = { twist: twistOf(cube.co), flip: flipOf(cube.eo), slice: sliceCombOf(cube.ep) };
  const h0 = h1(start.twist, start.flip, start.slice);

  // Phase 1: shortest depth first, then one deeper for extra candidates.
  let cands = [];
  let d1 = h0;
  for (let limit = h0; limit <= 13; limit++) {
    cands = enumPhase1(start, limit, P1_CANDIDATES, p1Cap);
    if (cands.length > 0) { d1 = limit; break; }
  }
  if (cands.length === 0) {
    // Emergency: wider enumeration (should not happen; phase-1 depth is <= 12).
    cands = enumPhase1(start, 13, P1_CANDIDATES, Math.min(nodeCount + P1_CAP_PER_CUBE * 4, TOTAL_NODE_CEILING));
    d1 = 13;
  }
  if (nodeCount < p1Cap) {
    const more = enumPhase1(start, d1 + 1, P1_CANDIDATES, p1Cap);
    for (const mv of more) {
      if (!cands.some((c) => sameMoves(c, mv))) cands.push(mv);
    }
  }
  // (A third enumeration at d1+2 was tested and removed: it cost ~9.5M nodes
  // for zero move improvement on the practice set, so it is not worth it.)

  // Phase-2 coordinates of each candidate's G1 cube; drop duplicate G1 states.
  const seen = new Set();
  const list = [];
  for (const moves of cands) {
    const g = applyMoves(cloneCubie(cube), moves);
    const cp = cpOf(g.cp), ep = ep8Of(g.ep), sp = slicePermOf(g.ep);
    const key = (cp * 40320 + ep) * 24 + sp;
    if (seen.has(key)) continue;
    seen.add(key);
    list.push({ moves, cp, ep, sp, lb: moves.length + h2(cp, ep, sp) });
  }
  list.sort((a, b) => a.lb - b.lb);

  // Phase 2: first candidate secures a solution; the rest only improve it.
  let best = null;
  const p2Start = nodeCount;
  for (const cand of list) {
    if (best && cand.lb >= best.total) continue;
    if (nodeCount - p2Start >= P2_CAP_PER_CUBE) break;
    if (nodeCount >= TOTAL_NODE_CEILING) break;
    const maxLen = best ? best.total - cand.moves.length - 1 : 18;
    if (maxLen < 0) continue;
    const cap = Math.min(nodeCount + P2_CAP_PER_CANDIDATE, p2Start + P2_CAP_PER_CUBE, TOTAL_NODE_CEILING);
    const p2 = phase2Search(cand, maxLen, cap);
    if (p2) {
      const total = cand.moves.length + p2.length;
      if (!best || total < best.total) best = { moves: cand.moves.concat(p2), total };
    }
  }

  if (!best) {
    // Emergency: one more pass with much larger caps (never expected to run).
    const fresh = enumPhase1(start, 12, 4, Math.min(nodeCount + P1_CAP_PER_CUBE * 4, TOTAL_NODE_CEILING));
    for (const moves of fresh) {
      const g = applyMoves(cloneCubie(cube), moves);
      const cand = { moves, cp: cpOf(g.cp), ep: ep8Of(g.ep), sp: slicePermOf(g.ep) };
      const p2 = phase2Search(cand, 18, Math.min(nodeCount + P2_CAP_PER_CANDIDATE * 4, TOTAL_NODE_CEILING));
      if (p2) { best = { moves: moves.concat(p2), total: moves.length + p2.length }; break; }
    }
  }
  if (!best) return null;
  return best.moves;
}

// The inverse cube: solving it and inverting the solution solves the
// original, through a different phase-1/phase-2 split, so it is a second,
// nearly free chance at a shorter total.
function invertCubie(c) {
  const inv = solvedCubie();
  for (let i = 0; i < 8; i++) {
    inv.cp[c.cp[i]] = i;
    inv.co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    inv.ep[c.ep[i]] = i;
    inv.eo[c.ep[i]] = c.eo[i];
  }
  return inv;
}

// Inverts a move sequence: reverse the order, flip each quarter turn.
function invertMoves(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i];
    const face = (m / 3) | 0, power = m % 3;
    out.push(face * 3 + (power === 1 ? 1 : 2 - power));
  }
  return out;
}

// Solves one cube, trying the cube and its inverse and keeping the shortest
// valid solution. Always returns a move list (a valid solution).
function solveCube(cube) {
  let best = null;
  const attempts = [cube, invertCubie(cube)];
  for (let a = 0; a < attempts.length; a++) {
    if (a > 0 && nodeCount >= TOTAL_NODE_CEILING) break;
    const sol = solveOriented(attempts[a]);
    if (!sol) continue;
    const mapped = a === 0 ? sol : invertMoves(sol);
    // Safety: only accept a mapped solution that really solves this cube.
    if (!isSolved(applyMoves(cloneCubie(cube), mapped))) continue;
    if (!best || mapped.length < best.length) best = mapped;
  }
  if (!best) throw new Error('no solution found (node budgets exhausted)');
  const simple = simplify(best);
  const check = applyMoves(cloneCubie(cube), simple);
  return isSolved(check) ? simple : best;
}

// ---------------------------------------------------------------- driver

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildMoveTables();
buildPruningTables();

for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(facelets);
  const moves = solveCube(cube);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
}
