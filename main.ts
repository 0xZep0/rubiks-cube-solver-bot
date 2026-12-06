// Rubik's Cube solver for make.fun rubiks-cube-solver-01: a two-phase (Kociemba-style) search written from the
// cube's 3D geometry. Cubie moves, facelet mapping and coordinates are derived in code from sticker positions and
// normals; move and pruning tables are built at startup by BFS. The search enumerates phase-1 solutions by
// increasing length, orders each length's candidates by their phase-2 lower bound, solves phase 2 optimally with
// a transposition cache, and repeats the whole search on six views of the cube (three subgroup axes, each also
// inverted), keeping the shortest solution found. Budgets count search nodes only, never the clock, so two runs
// on the same set write identical bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- geometry
const FACES = 'URFDLB';
const FACE_N = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const FACE_R = [[1, 0, 0], [0, 0, -1], [1, 0, 0], [1, 0, 0], [0, 0, 1], [-1, 0, 0]];
const FACE_U = [[0, 0, -1], [0, 1, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 1, 0]];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const faceOfNormal = (n) => FACE_N.findIndex((f) => f[0] === n[0] && f[1] === n[1] && f[2] === n[2]);
const faceletIndex = (p, n) => {
  const f = faceOfNormal(n);
  return f * 9 + (1 - dot(p, FACE_U[f])) * 3 + (dot(p, FACE_R[f]) + 1);
};

const CPOS = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
const EPOS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];
const axisNormal = (p, a) => { const n = [0, 0, 0]; n[a] = p[a]; return n; };
// Corner slots: slot 0 is the U/D normal; slots 1,2 follow in one consistent cyclic direction at every corner.
const CSLOT = CPOS.map((p) => {
  const y = axisNormal(p, 1), x = axisNormal(p, 0), z = axisNormal(p, 2);
  return dot(cross(y, x), p) > 0 ? [y, x, z] : [y, z, x];
});
// Edge slots: slot 0 is the U/D normal for UD edges and the F/B normal for slice edges.
const ESLOT = EPOS.map((p) => (p[1] !== 0 ? [axisNormal(p, 1), axisNormal(p, p[0] !== 0 ? 0 : 2)] : [axisNormal(p, 2), axisNormal(p, 0)]));
const slotIndex = (slots, n) => slots.findIndex((s) => s[0] === n[0] && s[1] === n[1] && s[2] === n[2]);

// A clockwise quarter turn of the face with normal n (seen from outside): rotation by -90 degrees about n.
const rotCW = (v, n) => {
  const c = cross(n, v), d = dot(n, v);
  return [n[0] * d - c[0], n[1] * d - c[1], n[2] * d - c[2]];
};

// Move tables for the 18 moves (face*3 + power, power 0/1/2 = quarter/half/counter-quarter):
// cp'[to] = cp[MCP[m][to]], co'[to] = (co[MCP[m][to]] + MCO[m][to]) % 3, likewise edges mod 2.
const MCP = [], MCO = [], MEP = [], MEO = [];
for (let f = 0; f < 6; f++) {
  const n = FACE_N[f];
  const qcp = new Int8Array(8), qco = new Int8Array(8), qep = new Int8Array(12), qeo = new Int8Array(12);
  CPOS.forEach((p, from) => {
    const to = dot(p, n) === 1 ? CPOS.findIndex((q) => { const r = rotCW(p, n); return q[0] === r[0] && q[1] === r[1] && q[2] === r[2]; }) : from;
    qcp[to] = from;
    qco[to] = dot(p, n) === 1 ? slotIndex(CSLOT[to], rotCW(CSLOT[from][0], n)) : 0;
  });
  EPOS.forEach((p, from) => {
    const to = dot(p, n) === 1 ? EPOS.findIndex((q) => { const r = rotCW(p, n); return q[0] === r[0] && q[1] === r[1] && q[2] === r[2]; }) : from;
    qep[to] = from;
    qeo[to] = dot(p, n) === 1 ? slotIndex(ESLOT[to], rotCW(ESLOT[from][0], n)) : 0;
  });
  let cp = qcp, co = qco, ep = qep, eo = qeo;
  for (let pw = 0; pw < 3; pw++) {
    MCP.push(cp); MCO.push(co); MEP.push(ep); MEO.push(eo);
    const ncp = new Int8Array(8), nco = new Int8Array(8), nep = new Int8Array(12), neo = new Int8Array(12);
    for (let to = 0; to < 8; to++) { ncp[to] = cp[qcp[to]]; nco[to] = (co[qcp[to]] + qco[to]) % 3; }
    for (let to = 0; to < 12; to++) { nep[to] = ep[qep[to]]; neo[to] = (eo[qep[to]] + qeo[to]) % 2; }
    cp = ncp; co = nco; ep = nep; eo = neo;
  }
}
const applyMove = (c, m) => {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let to = 0; to < 8; to++) { cp[to] = c.cp[MCP[m][to]]; co[to] = (c.co[MCP[m][to]] + MCO[m][to]) % 3; }
  for (let to = 0; to < 12; to++) { ep[to] = c.ep[MEP[m][to]]; eo[to] = (c.eo[MEP[m][to]] + MEO[m][to]) % 2; }
  return { cp, co, ep, eo };
};
const solvedCube = () => ({
  cp: Int8Array.from([0, 1, 2, 3, 4, 5, 6, 7]), co: new Int8Array(8),
  ep: Int8Array.from([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]), eo: new Int8Array(12),
});
const isSolved = (c) => {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
};
const invertCube = (c) => {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
};

// ---------------------------------------------------------------- facelets
const toFacelets = (c) => {
  const out = new Array(54);
  for (let f = 0; f < 6; f++) out[f * 9 + 4] = FACES[f];
  for (let i = 0; i < 8; i++) for (let s = 0; s < 3; s++) {
    out[faceletIndex(CPOS[i], CSLOT[i][s])] = FACES[faceOfNormal(CSLOT[c.cp[i]][(s - c.co[i] + 3) % 3])];
  }
  for (let i = 0; i < 12; i++) for (let s = 0; s < 2; s++) {
    out[faceletIndex(EPOS[i], ESLOT[i][s])] = FACES[faceOfNormal(ESLOT[c.ep[i]][(s - c.eo[i] + 2) % 2])];
  }
  return out.join('');
};
const fromFacelets = (s) => {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  for (let f = 0; f < 6; f++) if (s[f * 9 + 4] !== FACES[f]) return null;
  const c = solvedCube();
  const homeC = CSLOT.map((slots) => slots.map((n) => FACES[faceOfNormal(n)]).join(''));
  const homeE = ESLOT.map((slots) => slots.map((n) => FACES[faceOfNormal(n)]).join(''));
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    const col = [0, 1, 2].map((k) => s[faceletIndex(CPOS[i], CSLOT[i][k])]);
    const o = col.findIndex((x) => x === 'U' || x === 'D');
    if (o < 0) return null;
    const seq = col[o] + col[(o + 1) % 3] + col[(o + 2) % 3];
    const j = homeC.indexOf(seq);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[faceletIndex(EPOS[i], ESLOT[i][0])], b = s[faceletIndex(EPOS[i], ESLOT[i][1])];
    let j = homeE.indexOf(a + b), o = 0;
    if (j < 0) { j = homeE.indexOf(b + a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  return toFacelets(c) === s ? c : null;
};
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Whole-cube rotations (images of the x, y, z axes) taking the UD subgroup axis to FB and to RL.
const ROT = {
  UD: [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
  FB: [[1, 0, 0], [0, 0, 1], [0, -1, 0]],
  RL: [[0, 1, 0], [-1, 0, 0], [0, 0, 1]],
};
const rotVec = (R, v) => [0, 1, 2].map((i) => R[0][i] * v[0] + R[1][i] * v[1] + R[2][i] * v[2]);
const rotateFacelets = (s, R) => {
  const out = new Array(54);
  for (let f = 0; f < 6; f++) for (let row = 0; row < 3; row++) for (let col = 0; col < 3; col++) {
    const p = [0, 1, 2].map((i) => FACE_N[f][i] + FACE_R[f][i] * (col - 1) + FACE_U[f][i] * (1 - row));
    out[faceletIndex(rotVec(R, p), rotVec(R, FACE_N[f]))] = s[f * 9 + row * 3 + col];
  }
  const relabel = {};
  for (let f = 0; f < 6; f++) relabel[out[f * 9 + 4]] = FACES[f];
  return out.map((ch) => relabel[ch]).join('');
};
// A move in the rotated frame maps back to the original frame through the inverse rotation of its face normal.
const unrotateMove = (m, R) => {
  const n = FACE_N[(m / 3) | 0];
  const inv = [0, 1, 2].map((i) => R[i][0] * n[0] + R[i][1] * n[1] + R[i][2] * n[2]);
  return faceOfNormal(inv) * 3 + (m % 3);
};

// ---------------------------------------------------------------- coordinates
const C = Array.from({ length: 13 }, () => new Int32Array(13));
for (let n = 0; n < 13; n++) { C[n][0] = C[n][n] = 1; for (let k = 1; k < n; k++) C[n][k] = C[n - 1][k - 1] + C[n - 1][k]; }
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const combRank = (pos) => { let r = 0; for (let i = 0; i < pos.length; i++) r += C[pos[i]][i + 1]; return r; };
const combDecode = (rank, n, k) => {
  const pos = new Array(k);
  for (let i = k - 1; i >= 0; i--) { let p = i; while (C[p + 1][i + 1] <= rank) p++; pos[i] = p; rank -= C[p][i + 1]; }
  return pos;
};
const permRank = (vals, ids) => {
  let used = 0, r = 0;
  for (let i = 0; i < vals.length; i++) {
    let smaller = 0;
    for (let k = 0; k < ids.length; k++) if (ids[k] < vals[i] && !(used & (1 << ids[k]))) smaller++;
    r += smaller * FACT[vals.length - 1 - i];
    used |= 1 << vals[i];
  }
  return r;
};
const permDecode = (rank, ids) => {
  const pool = ids.slice(), out = [];
  for (let i = ids.length - 1; i >= 0; i--) {
    const j = (rank / FACT[i]) | 0; rank -= j * FACT[i];
    out.push(pool[j]);
    for (let k = j; k < pool.length - 1; k++) pool[k] = pool[k + 1];
    pool.length--;
  }
  return out;
};
const combCache = new Map(), permCache = new Map();
const combDecodeM = (rank, n, k) => {
  const key = (n * 13 + k) * 100000 + rank;
  let v = combCache.get(key);
  if (!v) { v = combDecode(rank, n, k); combCache.set(key, v); }
  return v;
};
const permDecodeM = (rank, ids) => {
  const key = ids.join(',') + ':' + rank;
  let v = permCache.get(key);
  if (!v) { v = permDecode(rank, ids); permCache.set(key, v); }
  return v;
};
const twistOf = (co) => { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + co[i]; return v; };
const flipOf = (eo) => { let v = 0; for (let i = 0; i < 11; i++) v = v * 2 + eo[i]; return v; };
// Slice rank counts from the last position backwards, so the solved cube (slice edges home) ranks 0.
const sliceOf = (ep) => {
  const pos = []; for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return C[11 - pos[3]][1] + C[11 - pos[2]][2] + C[11 - pos[1]][3] + C[11 - pos[0]][4];
};
const IDS6 = [0, 1, 2, 3, 4, 5], IDS4 = [8, 9, 10, 11];
const c6Of = (cp) => {
  let comb = 0, used = 0, perm = 0, x = 0;
  for (let i = 0; i < 8; i++) if (cp[i] < 6) {
    comb += C[i][x + 1];
    let smaller = 0;
    for (let v = 0; v < cp[i]; v++) if (!(used & (1 << v))) smaller++;
    perm += smaller * FACT[5 - x];
    used |= 1 << cp[i];
    x++;
  }
  return comb * 720 + perm;
};
const e6Of = (ep) => {
  let comb = 0, used = 0, perm = 0, x = 0;
  for (let i = 0; i < 8; i++) if (ep[i] < 6) {
    comb += C[i][x + 1];
    let smaller = 0;
    for (let v = 0; v < ep[i]; v++) if (!(used & (1 << v))) smaller++;
    perm += smaller * FACT[5 - x];
    used |= 1 << ep[i];
    x++;
  }
  return x === 6 ? comb * 720 + perm : -1;
};
const spOf = (ep) => (ep[8] >= 8 && ep[9] >= 8 && ep[10] >= 8 && ep[11] >= 8 ? permRank([ep[8], ep[9], ep[10], ep[11]], IDS4) : -1);
// Full slice coordinate: combination (as sliceOf) times 24 plus the slice edges' permutation in position order.
const sliceFullOf = (ep) => {
  let comb = 0, used = 0, perm = 0, x = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) {
    comb += C[11 - i][4 - x];
    let smaller = 0;
    for (let v = 8; v < ep[i]; v++) if (!(used & (1 << v))) smaller++;
    perm += smaller * FACT[3 - x];
    used |= 1 << ep[i];
    x++;
  }
  return comb * 24 + perm;
};
// Subset coordinates for edge cubies 0..2 and 3..5 among all 12 edge positions (1320 each).
const e3Of = (ep, lo) => {
  let comb = 0, used = 0, perm = 0, x = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= lo && ep[i] < lo + 3) {
    comb += C[i][x + 1];
    let smaller = 0;
    for (let v = lo; v < ep[i]; v++) if (!(used & (1 << v))) smaller++;
    perm += smaller * FACT[2 - x];
    used |= 1 << ep[i];
    x++;
  }
  return comb * 6 + perm;
};
const parityOf = (cp) => { let s = 0; for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cp[j] > cp[i]) s++; return s & 1; };

// Representative cubies for a coordinate value (used to build move tables).
const repTwist = (t) => { const co = new Int8Array(8); let s = 0; for (let i = 6; i >= 0; i--) { co[i] = t % 3; t = (t / 3) | 0; s += co[i]; } co[7] = (3 - (s % 3)) % 3; return co; };
const repFlip = (t) => { const eo = new Int8Array(12); let s = 0; for (let i = 10; i >= 0; i--) { eo[i] = t % 2; t = (t / 2) | 0; s += eo[i]; } eo[11] = s % 2; return eo; };
const repSlice = (r) => {
  const q = combDecodeM(r, 12, 4), pos = [11 - q[3], 11 - q[2], 11 - q[1], 11 - q[0]];
  const ep = new Int8Array(12), rest = [0, 1, 2, 3, 4, 5, 6, 7];
  pos.forEach((p, i) => { ep[p] = 8 + i; });
  for (let i = 0; i < 12; i++) if (!pos.includes(i)) ep[i] = rest.shift();
  return ep;
};
const repC6 = (r) => {
  const cp = new Int8Array(8), pos = combDecodeM((r / 720) | 0, 8, 6), vals = permDecodeM(r % 720, IDS6), rest = [6, 7];
  pos.forEach((p, i) => { cp[p] = vals[i]; });
  for (let i = 0; i < 8; i++) if (!pos.includes(i)) cp[i] = rest.shift();
  return cp;
};
const repE6 = (r) => {
  const ep = new Int8Array(12), pos = combDecodeM((r / 720) | 0, 8, 6), vals = permDecodeM(r % 720, IDS6), rest = [6, 7];
  pos.forEach((p, i) => { ep[p] = vals[i]; });
  for (let i = 0; i < 8; i++) if (!pos.includes(i)) ep[i] = rest.shift();
  for (let i = 8; i < 12; i++) ep[i] = i;
  return ep;
};
const repSP = (r) => {
  const ep = Int8Array.from([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);
  permDecodeM(r, IDS4).forEach((v, i) => { ep[8 + i] = v; });
  return ep;
};
const repSliceFull = (r) => {
  const q = combDecodeM((r / 24) | 0, 12, 4), pos = [11 - q[3], 11 - q[2], 11 - q[1], 11 - q[0]];
  const vals = permDecodeM(r % 24, IDS4);
  const ep = new Int8Array(12), rest = [0, 1, 2, 3, 4, 5, 6, 7];
  pos.forEach((p, i) => { ep[p] = vals[i]; });
  for (let i = 0; i < 12; i++) if (!pos.includes(i)) ep[i] = rest.shift();
  return ep;
};
const repE3 = (lo) => (r) => {
  const pos = combDecodeM((r / 6) | 0, 12, 3), vals = permDecodeM(r % 6, [lo, lo + 1, lo + 2]);
  const ep = new Int8Array(12), rest = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].filter((v) => v < lo || v > lo + 2);
  pos.forEach((p, i) => { ep[p] = vals[i]; });
  for (let i = 0; i < 12; i++) if (!pos.includes(i)) ep[i] = rest.shift();
  return ep;
};

// ---------------------------------------------------------------- tables
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN2 = new Uint8Array(18); for (const m of MOVES2) IN2[m] = 1;
const NEXT1 = [], NEXT2 = [];
for (let last = 0; last < 7; last++) {
  const a = [], b = [];
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) { a.push(m); if (IN2[m]) b.push(m); }
  }
  NEXT1.push(a); NEXT2.push(b);
}
const moveTable = (size, rep, apply, encode) => {
  const t = new Int16Array(size * 18);
  for (let i = 0; i < size; i++) {
    const state0 = rep(i);
    for (let f = 0; f < 6; f++) {
      let state = state0;
      for (let pw = 0; pw < 3; pw++) { state = apply(state, f * 3); t[i * 18 + f * 3 + pw] = encode(state); }
    }
  }
  return t;
};
const applyCO = (co, m) => { const o = new Int8Array(8); for (let to = 0; to < 8; to++) o[to] = (co[MCP[m][to]] + MCO[m][to]) % 3; return o; };
const applyEO = (eo, m) => { const o = new Int8Array(12); for (let to = 0; to < 12; to++) o[to] = (eo[MEP[m][to]] + MEO[m][to]) % 2; return o; };
const applyCP = (cp, m) => { const o = new Int8Array(8); for (let to = 0; to < 8; to++) o[to] = cp[MCP[m][to]]; return o; };
const applyEP = (ep, m) => { const o = new Int8Array(12); for (let to = 0; to < 12; to++) o[to] = ep[MEP[m][to]]; return o; };

const twistMove = moveTable(2187, repTwist, applyCO, twistOf);
const flipMove = moveTable(2048, repFlip, applyEO, flipOf);
const sliceMove = moveTable(495, repSlice, applyEP, sliceOf);
const c6Move = moveTable(20160, repC6, applyCP, c6Of);
const e6Move = moveTable(20160, repE6, applyEP, e6Of);
const spMove = moveTable(24, repSP, applyEP, spOf);
const sliceFullMove = moveTable(11880, repSliceFull, applyEP, sliceFullOf);
const e3aMove = moveTable(1320, repE3(0), applyEP, (ep) => e3Of(ep, 0));
const e3bMove = moveTable(1320, repE3(3), applyEP, (ep) => e3Of(ep, 3));
const sfComb = new Int16Array(11880);
for (let i = 0; i < 11880; i++) sfComb[i] = (i / 24) | 0;
// At phase-2 entry the two edge subsets merge into the e6 coordinate (both subset ranks are below 336 there).
const mergeE6 = new Int16Array(336 * 336).fill(-1);
{
  const ep = new Int8Array(12);
  for (let x = 0; x < 336; x++) {
    const posA = combDecodeM((x / 6) | 0, 12, 3), valA = permDecodeM(x % 6, [0, 1, 2]);
    for (let y = 0; y < 336; y++) {
      const posB = combDecodeM((y / 6) | 0, 12, 3), valB = permDecodeM(y % 6, [3, 4, 5]);
      ep.fill(-1);
      let ok = true;
      for (let i = 0; i < 3; i++) ep[posA[i]] = valA[i];
      for (let i = 0; i < 3; i++) { if (ep[posB[i]] !== -1) { ok = false; break; } ep[posB[i]] = valB[i]; }
      if (!ok) continue;
      let r = 6;
      for (let i = 0; i < 12; i++) if (ep[i] === -1) ep[i] = r++;
      mergeE6[x * 336 + y] = e6Of(ep);
    }
  }
}

const bfsPair = (sizeA, sizeB, moveA, moveB) => {
  const size = sizeA * sizeB;
  const dist = new Uint8Array(size).fill(255);
  const qA = new Int32Array(size), qB = new Int32Array(size);
  dist[0] = 0;
  let head = 0, tail = 1;
  const shift = sizeB === 2048 ? 11 : 0;
  while (head < tail) {
    const av = qA[head], bv = qB[head]; head++;
    const d = dist[shift ? (av << 11) + bv : av * sizeB + bv] + 1;
    const a = av * 18, b = bv * 18;
    for (let m = 0; m < 18; m++) {
      const na = moveA[a + m], nb = moveB[b + m];
      const j = shift ? (na << 11) + nb : na * sizeB + nb;
      if (dist[j] === 255) { dist[j] = d; qA[tail] = na; qB[tail] = nb; tail++; }
    }
  }
  return dist;
};
const parFlip = (m) => (m % 3 === 1 ? 0 : 1);
const bfsP2 = (moveX) => {
  const size = 20160 * 48;
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  dist[0] = 0; queue[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const i = queue[head++], d = dist[i] + 1;
    const par = i % 2, sp = ((i / 2) | 0) % 24, x = (i / 48) | 0, a = x * 18, b = sp * 18;
    for (let k = 0; k < 10; k++) {
      const m = MOVES2[k];
      const j = (moveX[a + m] * 24 + spMove[b + m]) * 2 + (par ^ parFlip(m));
      if (dist[j] === 255) { dist[j] = d; queue[tail++] = j; }
    }
  }
  return dist;
};
const sliceTwist = bfsPair(2187, 495, twistMove, sliceMove);
const sliceFlip = bfsPair(2048, 495, flipMove, sliceMove);
// The (twist, flip) table is built only to depth 8 and clamped there: deeper entries stay admissible (they
// understate the true distance) and the slice tables dominate the bound in that region anyway.
const twistFlip = (() => {
  const dist = new Uint8Array(2187 * 2048).fill(255);
  const qA = new Int32Array(2187 * 2048), qB = new Int32Array(2187 * 2048);
  dist[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const av = qA[head], bv = qB[head]; head++;
    const d = dist[(av << 11) + bv] + 1;
    if (d > 8) continue;
    const a = av * 18, b = bv * 18;
    for (let m = 0; m < 18; m++) {
      const na = twistMove[a + m], nb = flipMove[b + m], j = (na << 11) + nb;
      if (dist[j] === 255) { dist[j] = d; qA[tail] = na; qB[tail] = nb; tail++; }
    }
  }
  for (let i = 0; i < dist.length; i++) if (dist[i] === 255) dist[i] = 8;
  return dist;
})();
const p2A = bfsP2(c6Move);
const p2B = bfsP2(e6Move);
// All-moves lower bounds on the remaining total solution length, from corner and edge projections. Phase 1
// prunes with them: a branch whose corners or tracked edges are still far from home cannot finish in time.
const c6B = (() => {
  const dist = new Uint8Array(20160 * 2).fill(255);
  const qX = new Int32Array(20160 * 2), qP = new Int32Array(20160 * 2);
  dist[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const x = qX[head], par = qP[head]; head++;
    const d = dist[x * 2 + par] + 1, a = x * 18;
    for (let m = 0; m < 18; m++) {
      const nx = c6Move[a + m], np = par ^ parFlip(m), j = nx * 2 + np;
      if (dist[j] === 255) { dist[j] = d; qX[tail] = nx; qP[tail] = np; tail++; }
    }
  }
  return dist;
})();
// The e3b coordinate of the solved cube is 114 (cubies 3..5 sit at positions 3,4,5), so the pair goal is (0, 114).
const eB = (() => {
  const dist = new Uint8Array(1320 * 1320).fill(255);
  const qA = new Int32Array(1320 * 1320), qB = new Int32Array(1320 * 1320);
  dist[114] = 0; qB[0] = 114;
  let head = 0, tail = 1;
  while (head < tail) {
    const av = qA[head], bv = qB[head]; head++;
    const d = dist[av * 1320 + bv] + 1, a = av * 18, b = bv * 18;
    for (let m = 0; m < 18; m++) {
      const na = e3aMove[a + m], nb = e3bMove[b + m], j = na * 1320 + nb;
      if (dist[j] === 255) { dist[j] = d; qA[tail] = na; qB[tail] = nb; tail++; }
    }
  }
  return dist;
})();
const dist1 = (tw, fl, sl) => {
  let d = sliceTwist[tw * 495 + sl];
  const d2 = sliceFlip[fl * 495 + sl]; if (d2 > d) d = d2;
  const d3 = twistFlip[tw * 2048 + fl]; if (d3 > d) d = d3;
  return d;
};
// Derived move tables with the pruning-table row offsets folded in, so the search's inner loops only add.
const tw495 = new Int32Array(2187 * 18), tw2048 = new Int32Array(2187 * 18), fl495 = new Int32Array(2048 * 18);
const c648 = new Int32Array(20160 * 18), e648 = new Int32Array(20160 * 18), sp2 = new Int32Array(24 * 18);
for (let i = 0; i < 2187 * 18; i++) { tw495[i] = twistMove[i] * 495; tw2048[i] = twistMove[i] * 2048; }
for (let i = 0; i < 2048 * 18; i++) fl495[i] = flipMove[i] * 495;
for (let i = 0; i < 20160 * 18; i++) { c648[i] = c6Move[i] * 48; e648[i] = e6Move[i] * 48; }
for (let i = 0; i < 24 * 18; i++) sp2[i] = spMove[i] * 2;
const dist2 = (c6, e6, sp, par) => {
  const d = p2A[(c6 * 24 + sp) * 2 + par], d2 = p2B[(e6 * 24 + sp) * 2 + par];
  return d > d2 ? d : d2;
};

// ---------------------------------------------------------------- search
const path1 = new Int8Array(32), path2 = new Int8Array(32);
// Per-depth child buffers (move, coordinates, lower bound), filled and insertion-sorted in place. Phase 1 and
// phase 2 keep separate buffers: phase 2 runs inside phase 1's stack when a candidate chunk is processed.
const P1M = new Int32Array(32 * 18), P1A = new Int32Array(32 * 18), P1B = new Int32Array(32 * 18);
const P1C = new Int32Array(32 * 18), P1D = new Int32Array(32 * 18), P1E = new Int32Array(32 * 18);
const P1F = new Int32Array(32 * 18), P1G = new Int32Array(32 * 18), P1H = new Int32Array(32 * 18);
const sortKids1 = (base, n) => {
  for (let i = 1; i < n; i++) {
    const d = P1D[base + i], m = P1M[base + i], a = P1A[base + i], b = P1B[base + i], c = P1C[base + i];
    const e = P1E[base + i], f = P1F[base + i], g = P1G[base + i], h = P1H[base + i];
    let j = i - 1;
    while (j >= 0 && P1D[base + j] > d) {
      P1D[base + j + 1] = P1D[base + j]; P1M[base + j + 1] = P1M[base + j]; P1A[base + j + 1] = P1A[base + j];
      P1B[base + j + 1] = P1B[base + j]; P1C[base + j + 1] = P1C[base + j]; P1E[base + j + 1] = P1E[base + j];
      P1F[base + j + 1] = P1F[base + j]; P1G[base + j + 1] = P1G[base + j]; P1H[base + j + 1] = P1H[base + j];
      j--;
    }
    P1D[base + j + 1] = d; P1M[base + j + 1] = m; P1A[base + j + 1] = a; P1B[base + j + 1] = b; P1C[base + j + 1] = c;
    P1E[base + j + 1] = e; P1F[base + j + 1] = f; P1G[base + j + 1] = g; P1H[base + j + 1] = h;
  }
};
const P2M = new Int32Array(32 * 18), P2A = new Int32Array(32 * 18), P2B = new Int32Array(32 * 18);
const P2C = new Int32Array(32 * 18), P2D = new Int32Array(32 * 18), P2E = new Int32Array(32 * 18);
const sortKids = (M, A, B, Cc, D, E, base, n) => {
  for (let i = 1; i < n; i++) {
    const d = D[base + i], m = M[base + i], a = A[base + i], b = B[base + i], c = Cc[base + i], e = E[base + i];
    let j = i - 1;
    while (j >= 0 && D[base + j] > d) {
      D[base + j + 1] = D[base + j]; M[base + j + 1] = M[base + j]; A[base + j + 1] = A[base + j];
      B[base + j + 1] = B[base + j]; Cc[base + j + 1] = Cc[base + j]; E[base + j + 1] = E[base + j];
      j--;
    }
    D[base + j + 1] = d; M[base + j + 1] = m; A[base + j + 1] = a; B[base + j + 1] = b; Cc[base + j + 1] = c; E[base + j + 1] = e;
  }
};

function phase2Search(vs, c6, e6, sp, par, last, d2min, bound, cap) {
  const key = ((c6 * 20160 + e6) * 24 + sp) * 14 + par * 7 + last;
  const ent = vs.cache.get(key);
  if (ent) {
    if (ent.sol && ent.sol.length <= bound) return ent.sol;
    if (ent.lb > bound) return null;
  }
  let stopped = false;
  const dfs = (depth, togo, c6, e6, sp, par, last, d) => {
    if (++vs.nodes > cap) { stopped = true; return false; }
    if (d > togo) return false;
    if (togo === 0) return true;
    const base = depth * 18, lim = togo - 1;
    let n = 0;
    const next = NEXT2[last], a6 = c6 * 18, ae = e6 * 18, as = sp * 18;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const npar = par ^ parFlip(m);
      let nd = p2A[c648[a6 + m] + sp2[as + m] + npar];
      if (nd > lim) continue;
      const nd2 = p2B[e648[ae + m] + sp2[as + m] + npar];
      if (nd2 > lim) continue;
      if (nd2 > nd) nd = nd2;
      P2M[base + n] = m; P2A[base + n] = c6Move[a6 + m]; P2B[base + n] = e6Move[ae + m]; P2C[base + n] = spMove[as + m]; P2E[base + n] = npar; P2D[base + n] = nd; n++;
    }
    sortKids(P2M, P2A, P2B, P2C, P2D, P2E, base, n);
    for (let k = 0; k < n; k++) {
      const m = P2M[base + k];
      path2[depth] = m;
      if (dfs(depth + 1, lim, P2A[base + k], P2B[base + k], P2C[base + k], P2E[base + k], (m / 3) | 0, P2D[base + k])) return true;
      if (stopped) return false;
    }
    return false;
  };
  for (let d2 = d2min; d2 <= bound; d2++) {
    if (dfs(0, d2, c6, e6, sp, par, last, d2min)) {
      const sol = Array.from(path2.subarray(0, d2));
      vs.cache.set(key, { sol, lb: d2 });
      return sol;
    }
    if (stopped) return null;
  }
  vs.cache.set(key, { sol: null, lb: bound + 1 });
  return null;
}

// One variant search: phase-1 lengths increase; each length's candidates are tried best-first in phase 2.
// `cap` bounds vs.nodes (cumulative across calls); G holds the cube's global best (original frame).
function searchVariant(vs, cube, G, cap, d1cap = 12, d1start = -1) {
  const tw0 = twistOf(cube.co), fl0 = flipOf(cube.eo), sf0 = sliceFullOf(cube.ep);
  const c60 = c6Of(cube.cp), par0 = parityOf(cube.cp), ea0 = e3Of(cube.ep, 0), eb0 = e3Of(cube.ep, 3);
  // Candidates in flat typed arrays (moves packed 13 per slot), processed in chunks sorted by phase-2 bound.
  const cMoves = new Int8Array(2048 * 13), cLen = new Int8Array(2048);
  const cC6 = new Int32Array(2048), cE6 = new Int32Array(2048), cSP = new Int32Array(2048);
  const cPar = new Int32Array(2048), cLast = new Int32Array(2048), cD2 = new Int32Array(2048);
  const cIdx = new Int32Array(2048);
  let cN = 0;
  let stopped = false;
  const processCandidates = () => {
    for (let i = 0; i < cN; i++) cIdx[i] = i;
    cIdx.subarray(0, cN).sort((a, b) => cD2[a] - cD2[b] || a - b);
    for (let ii = 0; ii < cN; ii++) {
      if (vs.nodes >= cap) { stopped = true; break; }
      const i = cIdx[ii], len = cLen[i];
      const bound = G.bestLen - len - 1;
      if (cD2[i] > bound) continue;
      const sol = phase2Search(vs, cC6[i], cE6[i], cSP[i], cPar[i], cLast[i], cD2[i], bound, cap);
      if (sol && len + sol.length < G.bestLen) {
        const total = Array.from(cMoves.subarray(i * 13, i * 13 + len)).concat(sol);
        G.bestLen = total.length;
        G.best = vs.mapBack(total);
      }
    }
    cN = 0;
  };
  const collect = (depth, sf, c6, par, ea, eb) => {
    const e6 = mergeE6[ea * 336 + eb], sp = sf % 24;
    const d2min = dist2(c6, e6, sp, par);
    if (depth + d2min >= G.bestLen) return;
    const i = cN++;
    cMoves.set(path1.subarray(0, depth), i * 13);
    cLen[i] = depth; cC6[i] = c6; cE6[i] = e6; cSP[i] = sp; cPar[i] = par;
    cLast[i] = depth === 0 ? 6 : (path1[depth - 1] / 3) | 0; cD2[i] = d2min;
    if (cN >= 2000) processCandidates();
  };
  // Iterative phase-1 DFS over an explicit stack (per-depth state in the ST arrays, children in the P1 buffers).
  const STW = new Int32Array(32), SFL = new Int32Array(32), SSF = new Int32Array(32), SC6 = new Int32Array(32);
  const SPA = new Int32Array(32), SEA = new Int32Array(32), SEB = new Int32Array(32), SLA = new Int32Array(32);
  const SD = new Int32Array(32), SKN = new Int32Array(32), SKI = new Int32Array(32);
  const expand = (depth, togo) => {
    const tw = STW[depth], fl = SFL[depth], sf = SSF[depth], c6 = SC6[depth], par = SPA[depth];
    const ea = SEA[depth], eb = SEB[depth], last = SLA[depth];
    const base = depth * 18, lim = togo - 1, nd1 = depth + 1;
    const checkBound = nd1 + 8 >= G.bestLen;
    let n = 0;
    const next = NEXT1[last], at = tw * 18, af = fl * 18, as = sf * 18, ac = c6 * 18, aa = ea * 18, ab = eb * 18;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const nsf = sliceFullMove[as + m], nsl = sfComb[nsf];
      let nd = sliceTwist[tw495[at + m] + nsl];
      if (nd > lim) continue;
      const nd2 = sliceFlip[fl495[af + m] + nsl];
      if (nd2 > lim) continue;
      if (nd2 > nd) nd = nd2;
      const nfl = flipMove[af + m];
      const nd3 = twistFlip[tw2048[at + m] + nfl];
      if (nd3 > lim) continue;
      if (nd3 > nd) nd = nd3;
      const nc6 = c6Move[ac + m], npar = par ^ parFlip(m);
      const nea = e3aMove[aa + m], neb = e3bMove[ab + m];
      if (checkBound) {
        let bound = c6B[nc6 * 2 + npar];
        const eb2 = eB[nea * 1320 + neb]; if (eb2 > bound) bound = eb2;
        if (nd1 + bound >= G.bestLen) continue;
      }
      P1M[base + n] = m; P1A[base + n] = twistMove[at + m]; P1B[base + n] = nfl; P1C[base + n] = nsf;
      P1D[base + n] = nd; P1E[base + n] = nc6; P1F[base + n] = npar; P1G[base + n] = nea; P1H[base + n] = neb; n++;
    }
    sortKids1(base, n);
    SKN[depth] = n; SKI[depth] = 0;
  };
  const d0 = dist1(tw0, fl0, sfComb[sf0]);
  for (let d1 = d1start >= 0 ? d1start : d0; d1 <= d1cap && d1 < G.bestLen && !stopped; d1++) {
    STW[0] = tw0; SFL[0] = fl0; SSF[0] = sf0; SC6[0] = c60; SPA[0] = par0; SEA[0] = ea0; SEB[0] = eb0; SLA[0] = 6; SD[0] = d0;
    let depth = 0;
    if (++vs.nodes > cap) { stopped = true; break; }
    if (d1 === 0) {
      if (d0 === 0) collect(0, sf0, c60, par0, ea0, eb0);
    } else {
      expand(0, d1);
      while (depth >= 0 && !stopped) {
        if (SKI[depth] < SKN[depth]) {
          const base = depth * 18, k = SKI[depth]++;
          const m = P1M[base + k];
          path1[depth] = m;
          depth++;
          STW[depth] = P1A[base + k]; SFL[depth] = P1B[base + k]; SSF[depth] = P1C[base + k];
          SC6[depth] = P1E[base + k]; SPA[depth] = P1F[base + k]; SEA[depth] = P1G[base + k]; SEB[depth] = P1H[base + k];
          SLA[depth] = (m / 3) | 0; SD[depth] = P1D[base + k];
          if (++vs.nodes > cap) { stopped = true; break; }
          const togo = d1 - depth;
          if (togo === 0) {
            if (SD[depth] === 0 && !IN2[m]) collect(depth, SSF[depth], SC6[depth], SPA[depth], SEA[depth], SEB[depth]);
            depth--;
          } else {
            expand(depth, togo);
          }
        } else {
          depth--;
        }
      }
    }
    processCandidates();
  }
  return stopped;
}

const MIRROR = [[-1, 0, 0], [0, 1, 0], [0, 0, 1]];
const unmirrorMove = (m) => faceOfNormal(rotVec(MIRROR, FACE_N[(m / 3) | 0])) * 3 + [2, 1, 0][m % 3];

function makeVariants(facelets, cube) {
  const variants = [];
  for (const mirror of [false]) {
    for (const axis of ['UD', 'FB', 'RL']) {
      const R = ROT[axis];
      let rc = axis === 'UD' ? cube : fromFacelets(rotateFacelets(facelets, R));
      if (mirror) rc = fromFacelets(rotateFacelets(toFacelets(rc), MIRROR));
      for (const inv of [false, true]) {
        variants.push({
          cube: inv ? invertCube(rc) : rc,
          cache: new Map(),
          nodes: 0,
          mapBack: (moves) => {
            let ms = moves;
            if (inv) ms = ms.slice().reverse().map((m) => ((m / 3) | 0) * 3 + [2, 1, 0][m % 3]);
            if (mirror) ms = ms.map(unmirrorMove);
            if (axis !== 'UD') ms = ms.map((m) => unrotateMove(m, R));
            return ms;
          },
        });
      }
    }
  }
  return variants;
}

// Node budgets (work, not time). Calibrated so a 10-cube practice run stays well inside the 60s wall.
const TOTAL_NODES = 35000000;
const PASS_A_UD = 1700000;

function solveSet(cubes) {
  const states = cubes.map(({ facelets, cube }) => {
    const G = { best: null, bestLen: 31 };
    return { G, variants: cube && !isSolved(cube) ? makeVariants(facelets, cube) : null, cube };
  });
  // Pass A: the UD variant of every cube gets a first slice; establishes a solution and a length per cube.
  for (const st of states) {
    if (!st.variants) continue;
    const vs = st.variants[0];
    searchVariant(vs, vs.cube, st.G, vs.nodes + PASS_A_UD);
    if (!st.G.best) { // emergency: one deep single-variant search so the instance is answered
      searchVariant(vs, vs.cube, st.G, vs.nodes + 3000000);
    }
  }
  // Pass B: the remaining budget goes to cubes in proportion to how far their best length sits above 14,
  // hardest first, with unused slices rolling forward.
  let used = 0;
  for (const st of states) if (st.variants) for (const vs of st.variants) used += vs.nodes;
  let remaining = Math.max(0, TOTAL_NODES - used);
  const order = states.filter((st) => st.variants && st.G.bestLen > 14)
    .sort((a, b) => b.G.bestLen - a.G.bestLen);
  const weights = order.map((st) => 1);
  const wsum = weights.reduce((a, b) => a + b, 0) || 1;
  let pool = 0;
  // Variant order in pass B: inverted, rotated and mirrored views first (pass A gave UD its slice), UD last.
  const vOrder = [1, 3, 4, 5, 2];
  const passB = remaining;
  order.forEach((st, idx) => {
    let left = Math.floor(passB * weights[idx] / wsum) + pool;
    pool = 0;
    for (let vi = 0; vi < vOrder.length; vi++) {
      const vs = st.variants[vOrder[vi]];
      const before = vs.nodes;
      searchVariant(vs, vs.cube, st.G, before + left);
      left -= vs.nodes - before;
      if (left <= 0 || st.G.bestLen <= 14) break;
    }
    pool = Math.max(0, left);
  });
  // Pass C: cubes still at 20+ moves get phase-1 length 13 as well (decompositions that enter the subgroup
  // late), hardest first, from what is left of the budget.
  let usedC = 0;
  for (const st of states) if (st.variants) for (const vs of st.variants) usedC += vs.nodes;
  let leftC = Math.max(0, TOTAL_NODES - usedC);
  const hard = states.filter((st) => st.variants && st.G.bestLen >= 20).sort((a, b) => b.G.bestLen - a.G.bestLen);
  const vOrderC = [3, 1, 4, 5, 0, 2];
  for (const st of hard) {
    if (leftC <= 0) break;
    for (let vi = 0; vi < vOrderC.length && leftC > 0; vi++) {
      const vs = st.variants[vOrderC[vi]];
      const before = vs.nodes;
      searchVariant(vs, vs.cube, st.G, before + leftC, 13, 13);
      leftC -= vs.nodes - before;
      if (st.G.bestLen < 20) break;
    }
  }
  return states.map((st) => (st.cube && isSolved(st.cube) ? [] : st.G.best));
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const cubes = ids.map((id) => {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  let cube = null;
  try { cube = fromFacelets(facelets); } catch { cube = null; }
  return { facelets, cube };
});
const solutions = solveSet(cubes);
ids.forEach((id, i) => {
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (solutions[i] ?? []).map(moveName).join(' ') + '\n');
});
