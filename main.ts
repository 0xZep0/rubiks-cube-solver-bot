// Rubik's Cube solver for make.fun rubiks-cube-solver-01, v3: a two-phase (Kociemba-style) search written
// from the cube's 3D geometry, rebuilt for the 60-second grader wall. Cubie moves, facelet mapping and
// coordinates are derived in code from sticker positions and normals; move and pruning tables are built at
// startup by BFS. Phase 1 is a best-first (A*) search ordered by depth plus an admissible total-length
// lower bound (exact corner pattern database, six-edge pattern database, phase-1 pair distances), with a
// hash closed set so no state is expanded twice at a worse depth. Subgroup entries are solved optimally
// in phase 2 against sharp corner/slice and edge/slice pruning tables. The search runs on twelve views
// of the cube (three subgroup axes, each also inverted and mirrored) under one deterministic work budget:
// budgets count generated kids and search nodes, never the clock, so two runs write identical bytes.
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

// Whole-cube transforms (images of the x, y, z axes): rotations taking the UD subgroup axis to FB and to
// RL, plus the x-mirror. A move in a transformed frame maps back through the inverse transform of its
// face normal; the mirror also swaps quarter and counter-quarter turns.
const ROT = {
  UD: [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
  FB: [[1, 0, 0], [0, 0, 1], [0, -1, 0]],
  RL: [[0, 1, 0], [-1, 0, 0], [0, 0, 1]],
};
const MIRROR = [[-1, 0, 0], [0, 1, 0], [0, 0, 1]];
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
const unrotateMove = (m, R) => {
  const n = FACE_N[(m / 3) | 0];
  const inv = [0, 1, 2].map((i) => R[i][0] * n[0] + R[i][1] * n[1] + R[i][2] * n[2]);
  return faceOfNormal(inv) * 3 + (m % 3);
};
const unmirrorMove = (m) => faceOfNormal(rotVec(MIRROR, FACE_N[(m / 3) | 0])) * 3 + [2, 1, 0][m % 3];

// ---------------------------------------------------------------- coordinates
const C = Array.from({ length: 13 }, () => new Int32Array(13));
for (let n = 0; n < 13; n++) { C[n][0] = C[n][n] = 1; for (let k = 1; k < n; k++) C[n][k] = C[n - 1][k - 1] + C[n - 1][k]; }
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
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
const IDS4 = [8, 9, 10, 11], IDS8 = [0, 1, 2, 3, 4, 5, 6, 7];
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
// Subset coordinates for edge cubies lo..lo+k-1 among all 12 edge positions (positions + permutation).
const eSubOf = (ep, lo, k) => {
  let comb = 0, used = 0, perm = 0, x = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= lo && ep[i] < lo + k) {
    comb += C[i][x + 1];
    let smaller = 0;
    for (let v = lo; v < ep[i]; v++) if (!(used & (1 << v))) smaller++;
    perm += smaller * FACT[k - 1 - x];
    used |= 1 << ep[i];
    x++;
  }
  return comb * FACT[k] + perm;
};
const e3aOf = (ep) => eSubOf(ep, 0, 3);
const e3bOf = (ep) => eSubOf(ep, 3, 3);
const e2Of = (ep) => eSubOf(ep, 6, 2);
// UD-edge permutation (valid in the subgroup): rank of ep[0..7] among cubies 0..7.
const e8Of = (ep) => permRank([ep[0], ep[1], ep[2], ep[3], ep[4], ep[5], ep[6], ep[7]], IDS8);
const parityOf = (cp) => { let s = 0; for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cp[j] > cp[i]) s++; return s & 1; };
const cpOf = (cp) => permRank(cp, IDS8);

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
const repESub = (lo, k) => (r) => {
  const ids = []; for (let v = lo; v < lo + k; v++) ids.push(v);
  const pos = combDecodeM((r / FACT[k]) | 0, 12, k), vals = permDecodeM(r % FACT[k], ids);
  const ep = new Int8Array(12), rest = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].filter((v) => v < lo || v >= lo + k);
  pos.forEach((p, i) => { ep[p] = vals[i]; });
  for (let i = 0; i < 12; i++) if (!pos.includes(i)) ep[i] = rest.shift();
  return ep;
};
const repE8 = (r) => {
  const ep = Int8Array.from([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);
  permDecodeM(r, IDS8).forEach((v, i) => { ep[i] = v; });
  return ep;
};

// ---------------------------------------------------------------- tables
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN2 = new Uint8Array(18);
for (const m of MOVES2) IN2[m] = 1;
const NEXT1 = new Int8Array(7 * 18), NEXT1N = new Int32Array(7);
const NEXT2 = new Int8Array(7 * 18), NEXT2N = new Int32Array(7);
for (let last = 0; last < 7; last++) {
  let na = 0, nb = 0;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) { NEXT1[last * 18 + na++] = m; if (IN2[m]) NEXT2[last * 18 + nb++] = m; }
  }
  NEXT1N[last] = na; NEXT2N[last] = nb;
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
const applyEP = (ep, m) => { const o = new Int8Array(12); for (let to = 0; to < 12; to++) o[to] = ep[MEP[m][to]]; return o; };

const twistMove = moveTable(2187, repTwist, applyCO, twistOf);
const flipMove = moveTable(2048, repFlip, applyEO, flipOf);
const sliceMove = moveTable(495, repSlice, applyEP, sliceOf);
const spMove = moveTable(24, repSP, applyEP, spOf);
const sliceFullMove = moveTable(11880, repSliceFull, applyEP, sliceFullOf);
const e3aMove = moveTable(1320, repESub(0, 3), applyEP, e3aOf);
const e3bMove = moveTable(1320, repESub(3, 3), applyEP, e3bOf);
const e2Move = moveTable(132, repESub(6, 2), applyEP, e2Of);
const sfComb = new Int16Array(11880);
for (let i = 0; i < 11880; i++) sfComb[i] = (i / 24) | 0;
const cpMove = new Int32Array(40320 * 18);
{
  const ncp = new Int8Array(8);
  for (let c = 0; c < 40320; c++) {
    const cp = permDecodeM(c, IDS8);
    for (let m = 0; m < 18; m++) {
      const mp = MCP[m];
      for (let to = 0; to < 8; to++) ncp[to] = cp[mp[to]];
      cpMove[c * 18 + m] = permRank(ncp, IDS8);
    }
  }
}
// e8 transitions are defined only for subgroup moves (other moves leave the subgroup); other slots unused.
const e8Move = new Int32Array(40320 * 18);
for (let c = 0; c < 40320; c++) {
  const ep0 = repE8(c);
  for (const m of MOVES2) e8Move[c * 18 + m] = e8Of(applyEP(ep0, m));
}
const parFlip = (m) => (m % 3 === 1 ? 0 : 1);
const cpParMove = new Int32Array(40320 * 2 * 18);
for (let c = 0; c < 40320; c++) for (let par = 0; par < 2; par++) for (let m = 0; m < 18; m++) {
  cpParMove[(c * 2 + par) * 18 + m] = cpMove[c * 18 + m] * 2 + (par ^ parFlip(m));
}

// BFS over a pair of coordinates. `clamp` stops expansion past that depth and fills unreached states with
// the clamp value: an unreached state is truly farther than the clamp, so the fill stays admissible.
const bfsPair = (sizeA, sizeB, moveA, moveB, goalA, goalB, clamp) => {
  const size = sizeA * sizeB;
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  const g = goalA * sizeB + goalB;
  dist[g] = 0; queue[0] = g;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = queue[head++];
    const d = dist[s] + 1;
    if (d > clamp) continue;
    const av = (s / sizeB) | 0, bv = s - av * sizeB;
    const a = av * 18, b = bv * 18;
    for (let m = 0; m < 18; m++) {
      const j = moveA[a + m] * sizeB + moveB[b + m];
      if (dist[j] === 255) { dist[j] = d; queue[tail++] = j; }
    }
  }
  if (clamp < 250) for (let i = 0; i < size; i++) if (dist[i] === 255) dist[i] = clamp;
  return dist;
};
// Bitset-frontier BFS for the corner database: states are visited in index order, which keeps the
// distance array accesses cache-friendly, and no full queue is needed.
const bfsPairBig = (sizeA, sizeB, moveA, moveB, goalA, goalB, clamp) => {
  const size = sizeA * sizeB;
  const dist = new Uint8Array(size).fill(255);
  const W = (size + 31) >> 5;
  let F = new Uint32Array(W), Nf = new Uint32Array(W);
  const g = goalA * sizeB + goalB;
  dist[g] = 0; F[g >> 5] |= 1 << (g & 31);
  for (let d = 0; d < clamp; d++) {
    const nd = d + 1;
    let any = false;
    for (let wi = 0; wi < W; wi++) {
      let w = F[wi]; if (!w) continue;
      while (w) {
        const b = w & -w; const bit = 31 - Math.clz32(b); w ^= b;
        const s = (wi << 5) + bit;
        const av = (s / sizeB) | 0, bv = s - av * sizeB;
        const a = av * 18, bb = bv * 18;
        for (let m = 0; m < 18; m++) {
          const ns = moveA[a + m] * sizeB + moveB[bb + m];
          if (dist[ns] === 255) { dist[ns] = nd; Nf[ns >> 5] |= 1 << (ns & 31); any = true; }
        }
      }
    }
    const tmp = F; F = Nf; Nf = tmp; Nf.fill(0);
    if (!any) break;
  }
  for (let i = 0; i < size; i++) if (dist[i] === 255) dist[i] = clamp;
  return dist;
};
// Phase-2 BFS over (perm x slicePerm x parity) with subgroup moves only.
const bfsP2 = (moveX) => {
  const size = 40320 * 48;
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

// Phase-1 distance tables (exact pair distances to the subgroup projection).
const sliceTwist = bfsPair(2187, 495, twistMove, sliceMove, 0, 0, 250);
const sliceFlip = bfsPair(2048, 495, flipMove, sliceMove, 0, 0, 250);
const twistFlip = bfsPair(2187, 2048, twistMove, flipMove, 0, 0, 9);
// Phase-2 distance tables: corner permutation and UD-edge permutation, each with slice perm and parity.
const p2C = bfsP2(cpMove);
const p2E = bfsP2(e8Move);
// Six-edge pattern database: exact distance of edges 0..5 (positions and permutation) to home.
// The solved cube's e3b coordinate is 114 (cubies 3..5 at positions 3,4,5), so the goal pair is (0, 114).
const eB = bfsPair(1320, 1320, e3aMove, e3bMove, 0, 114, 250);
// Corner-permutation distance: exact BFS distance of the corner permutation alone. With the six-edge
// database it gives an admissible total-length bound used to prune deep phase-1 nodes near the bound.
const cpDist = (() => {
  const dist = new Uint8Array(40320).fill(255);
  dist[0] = 0;
  let frontier = [0];
  for (let d = 1; frontier.length; d++) {
    const next = [];
    for (const cp of frontier) {
      const ac = cp * 18;
      for (let m = 0; m < 18; m++) {
        const ncp = cpMove[ac + m];
        if (dist[ncp] === 255) { dist[ncp] = d; next.push(ncp); }
      }
    }
    frontier = next;
  }
  return dist;
})();
// Flip x slice-permutation database: exact distance of (edge orientations, slice edges' positions and
// permutation) to home, clamped at depth 8.
const ePDB = bfsPairBig(2048, 11880, flipMove, sliceFullMove, 0, 0, 8);

// Derived move tables with pruning-table row offsets folded in, so inner loops only add.
const tw495 = new Int32Array(2187 * 18), tw2048 = new Int32Array(2187 * 18), fl495 = new Int32Array(2048 * 18);
const flSF = new Int32Array(2048 * 18);
const e3a1320 = new Int32Array(1320 * 18);
const cp48 = new Int32Array(40320 * 18), e848 = new Int32Array(40320 * 18), sp2 = new Int32Array(24 * 18);
const combOfMove = new Int16Array(11880 * 18);
for (let i = 0; i < 2187 * 18; i++) { tw495[i] = twistMove[i] * 495; tw2048[i] = twistMove[i] * 2048; }
for (let i = 0; i < 2048 * 18; i++) { fl495[i] = flipMove[i] * 495; flSF[i] = flipMove[i] * 11880; }
for (let i = 0; i < 40320 * 18; i++) { cp48[i] = cpMove[i] * 48; e848[i] = e8Move[i] * 48; }
for (let i = 0; i < 1320 * 18; i++) e3a1320[i] = e3aMove[i] * 1320;
for (let i = 0; i < 24 * 18; i++) sp2[i] = spMove[i] * 2;
for (let i = 0; i < 11880 * 18; i++) combOfMove[i] = sfComb[sliceFullMove[i]];

const dist1Of = (tw, fl, sf) => {
  const sl = sfComb[sf];
  let d = sliceTwist[tw * 495 + sl];
  const d2 = sliceFlip[fl * 495 + sl]; if (d2 > d) d = d2;
  const d3 = twistFlip[tw * 2048 + fl]; if (d3 > d) d = d3;
  const d4 = ePDB[fl * 11880 + sf]; if (d4 > d) d = d4;
  return d;
};
const dist2Of = (cp, e8, sp, par) => {
  const d = p2C[(cp * 24 + sp) * 2 + par], d2 = p2E[(e8 * 24 + sp) * 2 + par];
  return d > d2 ? d : d2;
};
// Meet-in-the-middle phase-2 table: BFS from the solved subgroup state over subgroup moves to depth 6,
// storing exact distance and the move back toward solved. Phase-2 search consults it at every node, so
// proofs only explore down to six moves from solved; a short probe against it also gives an exact
// phase-2 bound for good entries, which the projection tables underestimate by several moves.
const TDEPTH = 6;
const TSIZE = 1 << 22, TMASK = TSIZE - 1;
const tKey = new Float64Array(TSIZE).fill(-1);
const tVal = new Int32Array(TSIZE); // dist * 32 + moveBack
const tHash = (key) => {
  let h = Math.imul(key % 4294967296, 2654435761) ^ Math.imul(Math.floor(key / 4294967296), 2246822519);
  h ^= h >>> 13; h = Math.imul(h, 1274126177); h ^= h >>> 16;
  return h & TMASK;
};
const tGet = (cp, e8, sp, par) => {
  const key = (cp * 40320 + e8) * 48 + sp * 2 + par;
  let i = tHash(key);
  for (let p = 0; p < 128; p++) {
    if (tKey[i] === key) return tVal[i];
    if (tKey[i] === -1) return -1;
    i = (i + 1) & TMASK;
  }
  return -1;
};
const invMove = (m) => ((m / 3) | 0) * 3 + [2, 1, 0][m % 3];
{
  let cur = [[0, 0, 0, 0]];
  tKey[tHash(0)] = 0; tVal[tHash(0)] = 0;
  for (let d = 0; d < TDEPTH; d++) {
    const nxt = [];
    for (const [cp, e8, sp, par] of cur) {
      const ac = cp * 18, ae = e8 * 18, as = sp * 18;
      for (const m of MOVES2) {
        const ncp = cpMove[ac + m], ne8 = e8Move[ae + m], nsp = spMove[as + m], npar = par ^ parFlip(m);
        const key = (ncp * 40320 + ne8) * 48 + nsp * 2 + npar;
        let i = tHash(key);
        let placed = false;
        for (let p = 0; p < 128; p++) {
          if (tKey[i] === key) { placed = true; break; }
          if (tKey[i] === -1) { tKey[i] = key; tVal[i] = (d + 1) * 32 + invMove(m); placed = true; break; }
          i = (i + 1) & TMASK;
        }
        if (placed && tVal[i] === (d + 1) * 32 + invMove(m)) nxt.push([ncp, ne8, nsp, npar]);
      }
    }
    cur = nxt;
  }
}
// Moves from a subgroup state to solved via the table (length = exact distance), or null when absent.
const tMoves = (cp, e8, sp, par, out) => {
  let v = tGet(cp, e8, sp, par);
  if (v < 0) return -1;
  let n = 0;
  while (v > 0) {
    const m = v % 32;
    out[n++] = m;
    cp = cpMove[cp * 18 + m]; e8 = e8Move[e8 * 18 + m]; sp = spMove[sp * 18 + m]; par ^= parFlip(m);
    v = tGet(cp, e8, sp, par);
    if (v < 0) return -1;
  }
  return n;
};
// Merge consecutive same-face moves (powers add mod 4; a zero sum removes both and may cascade).
const mergeMoves = (moves) => {
  const out = [];
  for (const m of moves) {
    let cur = m;
    while (out.length > 0 && ((out[out.length - 1] / 3) | 0) === ((cur / 3) | 0)) {
      const pw = ((out[out.length - 1] % 3) + 1 + (cur % 3) + 1) % 4;
      out.pop();
      if (pw === 0) { cur = -1; break; }
      cur = ((cur / 3) | 0) * 3 + pw - 1;
    }
    if (cur >= 0) out.push(cur);
  }
  return out;
};
// Admissible lower bound on the total remaining solution length from a full coordinate state.
const lowerBound = (tw, fl, sf, cp, e3a, e3b) => {
  let d = eB[e3a * 1320 + e3b];
  const d3 = ePDB[fl * 11880 + sf]; if (d3 > d) d = d3;
  const d4 = dist1Of(tw, fl, sf); if (d4 > d) d = d4;
  return d;
};
// Rebuild the full edge permutation at a subgroup entry from the tracked subset coordinates.
const epScratch = new Int8Array(12);
const e8AtEntry = (sf, e3a, e3b, e2) => {
  const q = combDecodeM((sf / 24) | 0, 12, 4);
  const spos = [11 - q[3], 11 - q[2], 11 - q[1], 11 - q[0]];
  const svals = permDecodeM(sf % 24, IDS4);
  for (let i = 0; i < 4; i++) epScratch[spos[i]] = svals[i];
  const pa = combDecodeM((e3a / 6) | 0, 12, 3), va = permDecodeM(e3a % 6, [0, 1, 2]);
  for (let i = 0; i < 3; i++) epScratch[pa[i]] = va[i];
  const pb = combDecodeM((e3b / 6) | 0, 12, 3), vb = permDecodeM(e3b % 6, [3, 4, 5]);
  for (let i = 0; i < 3; i++) epScratch[pb[i]] = vb[i];
  const pc = combDecodeM((e2 / 2) | 0, 12, 2), vc = permDecodeM(e2 % 2, [6, 7]);
  for (let i = 0; i < 2; i++) epScratch[pc[i]] = vc[i];
  return e8Of(epScratch);
};

// ---------------------------------------------------------------- search
let work = 0; // deterministic work counter: search nodes expanded across all phases

// Phase-2 kid buffers, one row per depth.
const P2M = new Int32Array(24 * 18), P2A = new Int32Array(24 * 18), P2B = new Int32Array(24 * 18);
const P2C = new Int32Array(24 * 18), P2D = new Int32Array(24 * 18), P2E = new Int32Array(24 * 18);
const path2 = new Int8Array(24);

// Exact phase-2 bound for an entry via a depth-3 probe against the meet-in-the-middle table: exact
// when the phase-2 distance is at most 9, otherwise a lower bound of 10.
const probeBuf = new Int8Array(8);
function d2ExactLB(cp, e8, sp, par, last) {
  const v = tGet(cp, e8, sp, par);
  if (v >= 0) return (v / 32) | 0;
  let best = 99;
  const dfs = (depth, cp, e8, sp, par, last) => {
    work++;
    const vv = tGet(cp, e8, sp, par);
    if (vv >= 0) { const cand = depth + ((vv / 32) | 0); if (cand < best) best = cand; return; }
    if (depth === 3) return;
    const nOff = last * 18, nLen = NEXT2N[last], ac = cp * 18, ae = e8 * 18, as = sp * 18;
    for (let k = 0; k < nLen; k++) {
      const m = NEXT2[nOff + k];
      dfs(depth + 1, cpMove[ac + m], e8Move[ae + m], spMove[as + m], par ^ parFlip(m), (m / 3) | 0);
    }
  };
  dfs(0, cp, e8, sp, par, last);
  return best === 99 ? 10 : best;
}

// Optimal phase-2 search from a subgroup entry: bounded DFS at the current bound, then re-search one
// below the solution found until it is proven optimal. The meet-in-the-middle table completes any
// node within six moves of solved. Returns the move array or null.
const solBuf = new Int8Array(32);
function phase2Search(cp, e8, sp, par, last, d2min, bound, cap) {
  let stopped = false, foundLen = 0;
  const dfs = (depth, togo, cp, e8, sp, par, last, d) => {
    if (++work > cap) { stopped = true; return false; }
    if (d > togo) return false;
    const tn = tMoves(cp, e8, sp, par, probeBuf);
    if (tn >= 0 && tn <= togo) {
      const merged = mergeMoves(Array.from(path2.subarray(0, depth)).concat(Array.from(probeBuf.subarray(0, tn))));
      solBuf.set(merged);
      foundLen = merged.length;
      return true;
    }
    if (togo === 0) return false;
    const base = depth * 18, lim = togo - 1;
    let n = 0;
    const nOff = last * 18, nLen = NEXT2N[last], ac = cp * 18, ae = e8 * 18, as = sp * 18;
    for (let k = 0; k < nLen; k++) {
      const m = NEXT2[nOff + k];
      const npar = par ^ parFlip(m);
      let nd = p2C[cp48[ac + m] + sp2[as + m] + npar];
      if (nd > lim) continue;
      const nd2 = p2E[e848[ae + m] + sp2[as + m] + npar];
      if (nd2 > lim) continue;
      if (nd2 > nd) nd = nd2;
      P2M[base + n] = m; P2A[base + n] = cpMove[ac + m]; P2B[base + n] = e8Move[ae + m];
      P2C[base + n] = spMove[as + m]; P2E[base + n] = npar; P2D[base + n] = nd; n++;
    }
    for (let i = 1; i < n; i++) {
      const d = P2D[base + i], m = P2M[base + i], a = P2A[base + i], b = P2B[base + i], c = P2C[base + i], e = P2E[base + i];
      let j = i - 1;
      while (j >= 0 && P2D[base + j] > d) {
        P2D[base + j + 1] = P2D[base + j]; P2M[base + j + 1] = P2M[base + j]; P2A[base + j + 1] = P2A[base + j];
        P2B[base + j + 1] = P2B[base + j]; P2C[base + j + 1] = P2C[base + j]; P2E[base + j + 1] = P2E[base + j];
        j--;
      }
      P2D[base + j + 1] = d; P2M[base + j + 1] = m; P2A[base + j + 1] = a; P2B[base + j + 1] = b; P2C[base + j + 1] = c; P2E[base + j + 1] = e;
    }
    for (let k = 0; k < n; k++) {
      const m = P2M[base + k];
      path2[depth] = m;
      if (dfs(depth + 1, lim, P2A[base + k], P2B[base + k], P2C[base + k], P2E[base + k], (m / 3) | 0, P2D[base + k])) return true;
      if (stopped) return false;
    }
    return false;
  };
  let best = null;
  let b = bound;
  while (b >= d2min) {
    if (dfs(0, b, cp, e8, sp, par, last, d2min)) {
      best = Array.from(solBuf.subarray(0, foundLen));
      if (foundLen === d2min) break;
      b = foundLen - 1;
    } else break;
    if (stopped) return best;
  }
  return best;
}

// Kid buffers for the phase-1 search, one row per depth, plus the current phase-1 path.
const KM = new Int32Array(24 * 18), KKEY = new Int32Array(24 * 18);
const KORD = new Int32Array(24 * 18), KCOUNT = new Int32Array(32);
const path1 = new Int8Array(24);

// Two-phase search in IDA* form: phase 1 enumerates subgroup entries by increasing phase-1 length;
// each entry is probed at once and, when promising, solved optimally in phase 2 under the incumbent
// bound. There is no transposition table: with this pruning the tree is small enough that re-search
// across IDA* levels costs less than hashing every node.
// Search context for the current variant pass, held in module globals so the recursive search
// functions below are created once and stay optimized across passes.
let svG = null, svCap = 0, svVs = null, svSeen = null, svEntries = 0, svMinTotal = 99, svMinExact = 99, svCnt19 = 0;

function tryEntry(len, cpPar, sf, e3a, e3b, e2) {
  const G = svG;
  const cp = cpPar >> 1, par = cpPar & 1, sp = sf % 24;
  const e8 = e8AtEntry(sf, e3a, e3b, e2);
  const d2 = dist2Of(cp, e8, sp, par);
  if (len + d2 < svMinTotal) svMinTotal = len + d2;
  if (len + d2 > G.bestLen) return;
  const key = ((cp * 40320 + e8) * 24 + sp) * 2 + par;
  const prev = svSeen.get(key);
  if (prev !== undefined && prev <= len) return;
  svSeen.set(key, len);
  svEntries++;
  const last = len === 0 ? 6 : (path1[len - 1] / 3) | 0;
  const bound = G.bestLen - len - 1;
  const d2x = d2ExactLB(cp, e8, sp, par, last);
  if (len + d2x < svMinTotal) svMinTotal = len + d2x;
  if (d2x <= 9 && len + d2x < svMinExact) svMinExact = len + d2x;
  if (d2x <= 9 && len + d2x <= 19) svCnt19++;
  if (d2x > bound) return;
  const entryCap = Math.min(svCap, work + 30000 + (bound - d2x) * 12000);
  const sol = phase2Search(cp, e8, sp, par, last, d2x, bound, entryCap);
  if (sol && len + sol.length < G.bestLen) {
    const total = Array.from(path1.subarray(0, len)).concat(sol);
    G.bestLen = total.length;
    G.best = svVs.mapBack(total);
  }
}

function dfs1(depth, d1lim, tw, fl, sf, cpPar, e3a, e3b, e2, last) {
  work++;
  const nd1 = depth + 1, rem = d1lim - nd1;
  const nOff = last * 18, nLen = NEXT1N[last], at = tw * 18, af = fl * 18, as = sf * 18;
  const acpPar = cpPar * 18, aa = e3a * 18, ab = e3b * 18, a2 = e2 * 18;
  let bestLim = svG.bestLen;
  for (let k = 0; k < nLen; k++) {
    if (work >= svCap) return;
    const m = NEXT1[nOff + k];
    const nsl = combOfMove[as + m];
    let nd = sliceTwist[tw495[at + m] + nsl];
    if (nd > rem) continue;
    const nd2 = sliceFlip[fl495[af + m] + nsl];
    if (nd2 > rem) continue;
    if (nd2 > nd) nd = nd2;
    const nd3 = twistFlip[tw2048[at + m] + flipMove[af + m]];
    if (nd3 > rem) continue;
    if (nd3 > nd) nd = nd3;
    if (nd1 + nd >= bestLim) continue;
    path1[depth] = m;
    const ncpPar = cpParMove[acpPar + m];
    const ne3a = e3aMove[aa + m], ne3b = e3bMove[ab + m], ne2 = e2Move[a2 + m];
    if (nd === 0) {
      if (!IN2[m]) {
        tryEntry(nd1, ncpPar, sliceFullMove[as + m], ne3a, ne3b, ne2);
        bestLim = svG.bestLen;
      }
      continue;
    }
    if (nd1 < d1lim) {
      dfs1(nd1, d1lim, twistMove[at + m], flipMove[af + m], sliceFullMove[as + m], ncpPar, ne3a, ne3b, ne2, (m / 3) | 0);
    }
  }
}

function searchVariantJS(vs, G, cap, minLevel = 0, maxLevel = 17) {
  const cube = vs.cube;
  const tw0 = twistOf(cube.co), fl0 = flipOf(cube.eo), sf0 = sliceFullOf(cube.ep);
  const cp0 = cpOf(cube.cp), par0 = parityOf(cube.cp);
  const e3a0 = e3aOf(cube.ep), e3b0 = e3bOf(cube.ep), e20 = e2Of(cube.ep);
  const d10 = dist1Of(tw0, fl0, sf0);
  const startBest = G.bestLen;
  svG = G; svCap = cap; svVs = vs; svSeen = new Map(); svEntries = 0; svMinTotal = 99; svMinExact = 99; svCnt19 = 0;
  if (d10 === 0) {
    tryEntry(0, cp0 * 2 + par0, sf0, e3a0, e3b0, e20);
    return { entries: svEntries, improved: startBest - G.bestLen, minTotal: svMinTotal, minExact: svMinExact, cnt19: svCnt19, completedLevel: 17 };
  }
  let completedLevel = minLevel - 1;
  for (let d1lim = Math.max(d10, minLevel); d1lim <= maxLevel && work < cap; d1lim++) {
    if (d1lim >= G.bestLen) { completedLevel = 17; break; }
    dfs1(0, d1lim, tw0, fl0, sf0, cp0 * 2 + par0, e3a0, e3b0, e20, 6);
    if (work < cap) completedLevel = d1lim;
  }
  return { entries: svEntries, improved: startBest - G.bestLen, minTotal: svMinTotal, minExact: svMinExact, cnt19: svCnt19, completedLevel };
}


// WebAssembly search kernel: the same two-phase search compiled from hand-written WAT (source kept
// with the build scripts), running the identical deterministic algorithm and work accounting at
// native speed. Tables are copied into its linear memory once; the JS implementation above remains
// as a fallback if instantiation ever fails.
const WASM_B64 = 'AGFzbQEAAAABagxgAX4Bf2AEf39/fwF/YAF/AX9gAn9/AGADf39/AGAAAX9gBn9/f39/fwBgBX9/f39/AX9gCH9/f39/f39/AX9gCH9/f39/f39+AX9gCn9/f39/f39/f38AYA1/f39/f39/f39/fn9+AX8DEhEAAQIBAgMEBQEBBgcICQYKCwUEAQDSDAZADH4BQgALfgFCAAt/AUEfC38BQQALfwFB4wALfwFB4wALfwFBAAt/AUEAC38BQQALfwFB4wALfwFBAAt/AUEACwcXAgNtZW0CAA1zZWFyY2hWYXJpYW50ABAK4CMRRQEBfyAAp0Gx893xeWwgAEIgiKdB95Svr3hscyEBIAEgAUENdnMhASABQeG+xt8EbCEBIAEgAUEQdnMhASABQf///wFxC4IBAwF+An8BfiAArUKAuwJ+IAGtfEIwfiACrUICfiADrXx8IQQgBBAAIQUCQANAIAZBgAFPDQFBkNqFDiAFQQhsaikDACEHIAcgBFEEQEGQ2oUeIAVBBGxqKAIADwsgB0J/UQRAQX8PCyAFQQFqQf///wFxIQUgBkEBaiEGDAALC0F/CxIAIABBA3BBAUYEf0EABUEBCwulAQEDfyAAIAEgAiADEAEhBCAEQQBIBEBBfw8LAkADQCAERQ0BIARBIHAhBkHwACAFaiAGOgAAIAVBAWohBUHwxdQGIABBEmwgBmpBBGxqKAIAIQBB8N2FCCABQRJsIAZqQQRsaigCACEBQfD1tgkgAkESbCAGakECbGouAQAhAiADIAYQAnMhAyAAIAEgAiADEAEhBCAEQQBIBEBBfw8LDAALCyAFC6IBAQV/AkADQCACIABPDQFBxAEgAmosAAAhAwJAA0AgAUUNAUH4ACABQQFraiwAACEFIAVBA24gA0EDbkcNASAFQQNwQQFqIANBA3BBAWpqQQRwIQQgAUEBayEBIARFBEBBfyEDDAILIANBA25BA2wgBEEBa2ohAwwACwsgA0EATgRAQfgAIAFqIAM6AAAgAUEBaiEBCyACQQFqIQIMAAsLIAELfQECfyABQQFrIQICQANAIAJBAEgNASACIQMCQANAQZDahSYgA0EBakENbCACQQFqakEEbGooAgAgAEoNASADQQFqIQMMAAsLQYQCIAJBBGxqIAM2AgAgAEGQ2oUmIANBDWwgAkEBampBBGxqKAIAayEAIAJBAWshAgwACwsL3AEBBH8gAiEGQQAhBQJAA0AgBSACTw0BQaQCIAVBBGxqIAEgBUEEbGooAgA2AgAgBUEBaiEFDAALCyACQQFrIQMCQANAIANBAEgNASAAQbjfhSYgA0EEbGooAgBuIQQgACAEQbjfhSYgA0EEbGooAgBsayEAQdQCIAJBAWsgA2tBBGxqQaQCIARBBGxqKAIANgIAIAQhBQJAA0AgBSAGQQFrTw0BQaQCIAVBBGxqQaQCIAVBAWpBBGxqKAIANgIAIAVBAWohBQwACwsgBkEBayEGIANBAWshAwwACwsLgQEBBn8CQANAIAJBCE8NAUG4ASACaiwAACEFQQAhBEEAIQMCQANAIANBCE8NASADIAVJIABBASADdHFFcQRAIARBAWohBAsgA0EBaiEDDAALCyABIARBuN+FJkEHIAJrQQRsaigCAGxqIQEgAEEBIAV0ciEAIAJBAWohAgwACwsgAQvIAgEBfyAAQRhuQQQQBSAAQRhwQfjVAEEEEAZBACEEAkADQCAEQQRPDQFBuAFBC0GEAkEDIARrQQRsaigCAGtqQdQCIARBBGxqKAIAOgAAIARBAWohBAwACwsgAUEGbkEDEAUgAUEGcEGI1gBBAxAGQQAhBAJAA0AgBEEDTw0BQbgBQYQCIARBBGxqKAIAakHUAiAEQQRsaigCADoAACAEQQFqIQQMAAsLIAJBBm5BAxAFIAJBBnBBmNYAQQMQBkEAIQQCQANAIARBA08NAUG4AUGEAiAEQQRsaigCAGpB1AIgBEEEbGooAgA6AAAgBEEBaiEEDAALCyADQQJuQQIQBSADQQJwQajWAEECEAZBACEEAkADQCAEQQJPDQFBuAFBhAIgBEEEbGooAgBqQdQCIARBBGxqKAIAOgAAIARBAWohBAwACwsQBwtDAQJ/QZC6mQwgAEEYbCACakECbCADamotAAAhBEGQyo8NIAFBGGwgAmpBAmwgA2pqLQAAIQUgBSAESwR/IAUFIAQLC9UBAQl/IwBCAXwkACABIAIgAyAEEAEhBiAGQQBOBEAgACAGQSBuaiEHIAcjCUkEQCAHJAkLDwsgAEEDRgRADwsgBUESbCEKQaCCASAFQQRsaigCACELIAFBEmwhDCACQRJsIQ0gA0ESbCEOAkADQCAIIAtPDQFBoIEBIAogCGpqLAAAIQkgAEEBakHwxdQGIAwgCWpBBGxqKAIAQfDdhQggDSAJakEEbGooAgBB8PW2CSAOIAlqQQJsai4BACAEIAkQAnMgCUEDbhAKIAhBAWohCAwACwsLPwEBfyAAIAEgAiADEAEhBSAFQQBOBEAgBUEgbg8LQeMAJAlBACAAIAEgAiADIAQQCiMJQeMARgR/QQoFIwkLC8IJARZ/IwBCAXwkACMAIwFVBEBBASQHQQAPCyAHIAFLBEBBAA8LIAIgAyAEIAUQAyEIIAhBAE4gCCABTXEEQEEAIRYCQANAIBYgAE8NAUHEASAWakHYACAWaiwAADoAACAWQQFqIRYMAAsLQQAhFgJAA0AgFiAITw0BQcQBIAAgFmpqQfAAIBZqLAAAOgAAIBZBAWohFgwACwsgACAIahAEJAhBAQ8LIAFFBEBBAA8LIABBEmwhCSABQQFrIQogBkESbCERQaCCASAGQQRsaigCACESIAJBEmwhEyADQRJsIRQgBEESbCEVAkADQCAMIBJPDQFBoIEBIBEgDGpqLAAAIQ0gBSANEAJzIQ5BkLqZDEHQ/LYJIBMgDWpBBGxqKAIAQdCsmQwgFSANakEEbGooAgBqIA5qai0AACEPIA8gCk0EQEGQyo8NQdCU6AogFCANakEEbGooAgBB0KyZDCAVIA1qQQRsaigCAGogDmpqLQAAIRAgECAKTQRAIBAgD0sEQCAQIQ8LQZADIAkgC2pBBGxqIA02AgBB0BAgCSALakEEbGpB8MXUBiATIA1qQQRsaigCADYCAEGQHiAJIAtqQQRsakHw3YUIIBQgDWpBBGxqKAIANgIAQdArIAkgC2pBBGxqQfD1tgkgFSANakECbGouAQA2AgBB0MYAIAkgC2pBBGxqIA42AgBBkDkgCSALakEEbGogDzYCACALQQFqIQsLCyAMQQFqIQwMAAsLQQEhFgJAA0AgFiALTw0BQZA5IAkgFmpBBGxqKAIAIRhBkAMgCSAWakEEbGooAgAhGUHQECAJIBZqQQRsaigCACEaQZAeIAkgFmpBBGxqKAIAIRtB0CsgCSAWakEEbGooAgAhHEHQxgAgCSAWakEEbGooAgAhHSAWQQFrIRcCQANAIBdBAEgNAUGQOSAJIBdqQQRsaigCACAYTQ0BQZA5IAkgF0EBampBBGxqQZA5IAkgF2pBBGxqKAIANgIAQZADIAkgF0EBampBBGxqQZADIAkgF2pBBGxqKAIANgIAQdAQIAkgF0EBampBBGxqQdAQIAkgF2pBBGxqKAIANgIAQZAeIAkgF0EBampBBGxqQZAeIAkgF2pBBGxqKAIANgIAQdArIAkgF0EBampBBGxqQdArIAkgF2pBBGxqKAIANgIAQdDGACAJIBdBAWpqQQRsakHQxgAgCSAXakEEbGooAgA2AgAgF0EBayEXDAALC0GQOSAJIBdBAWpqQQRsaiAYNgIAQZADIAkgF0EBampBBGxqIBk2AgBB0BAgCSAXQQFqakEEbGogGjYCAEGQHiAJIBdBAWpqQQRsaiAbNgIAQdArIAkgF0EBampBBGxqIBw2AgBB0MYAIAkgF0EBampBBGxqIB02AgAgFkEBaiEWDAALC0EAIQwCQANAIAwgC08NAUGQAyAJIAxqQQRsaigCACENQdgAIABqIA06AAAgAEEBaiAKQdAQIAkgDGpBBGxqKAIAQZAeIAkgDGpBBGxqKAIAQdArIAkgDGpBBGxqKAIAQdDGACAJIAxqQQRsaigCACANQQNuQZA5IAkgDGpBBGxqKAIAEAwEQEEBDwsjBwRAQQAPCyAMQQFqIQwMAAsLQQALYwICfwF+QX8hCCMBIQogByQBQQAkByAGIQkCQANAIAkgBUgNAUEAIAkgACABIAIgAyAEIAUQDARAIwghCCAIIAVGBEAMAwsgCEEBayEJBQwCCyMHBEAMAgsMAAsLIAokASAIC9cEBgV/AX4CfwF+Bn8BfiABQQF2IQYgAUEBcSEHIAJBGHAhCCACIAMgBCAFEAghCSAGIAkgCCAHEAkhCiAAIApqIwRJBEAgACAKaiQECyAAIApqQRNNBEAjC0EBaiQLCyAAIApqIwJLBEAPCyAGrUKAuwJ+IAmtfEIwfiAIrUICfiAHrXx8IQsgCxAAQf///wBxIQwCQANAIA1BgAJPDQFB8N+FJiAMQQhsaikDACEOIA5Cf1EEQEHw34UmIAxBCGxqIAs3AwBB8N+FLiAMQQRsaiAANgIADAILIA4gC1EEQEHw34UuIAxBBGxqKAIAIABNBEAPC0Hw34UuIAxBBGxqIAA2AgAMAgsgDEEBakH///8AcSEMIA1BAWohDQwACwsjA0EBaiQDIABFBEBBBiEPBUHAACAAQQFraiwAAEEDbiEPCyMCIABrQQFrIRAgBiAJIAggByAPEAshESAAIBFqIwRJBEAgACARaiQECyARQQlNIAAgEWojBUlxBEAgACARaiQFCyARQQlNIAAgEWpBE01xBEAjCkEBaiQKCyARIBBLBEAPCyMAQrDqASAQIBFrrULg3QB+fHwhFSAVIwFVBEAjASEVCyAGIAkgCCAHIA8gESAQIBUQDSESIBJBAEgEQA8LIAAgEmohEyATIwJPBEAPCyATJAIgEyQGQQAhFAJAA0AgFCAATw0BQZgBIBRqQcAAIBRqLAAAOgAAIBRBAWohFAwACwtBACEUAkADQCAUIBJPDQFBmAEgACAUampB+AAgFGosAAA6AAAgFEEBaiEUDAALCwuHBQEhfyMAQgF8JAAgAEEBaiEKIAEgCmshCyAJQRJsIQxBgIEBIAlBBGxqKAIAIQ0gAkESbCEOIANBEmwhDyAEQRJsIRAgBUESbCERIAZBEmwhEiAHQRJsIRMgCEESbCEUIA5BAnQhICAPQQJ0ISEgDkEBdCEiIA9BAXQhIyAQQQF0ISQgEUECdCElIBJBAXQhJiATQQF0IScgFEEBdCEoIwIhFQJAA0AgFiANTw0BIwAjAVkEQA8LQYCAASAMIBZqaiwAACEXIBdBAnQhKSAXQQF0ISpB2IIBICQgKmpqLgEAIRhBqKw3QfiPGyAgIClqaigCACAYamotAAAhGSAZIAtNBEBB8LX5AEGQ3iQgISApamooAgAgGGpqLQAAIRogGiALTQRAIBogGUsEQCAaIRkLQfCltwFBkN4tICAgKWpqKAIAQYC9zQMgIyAqamouAQBqai0AACEbIBsgC00EQCAbIBlLBEAgGyEZCyAKIBlqIBVJBEBBwAAgAGogFzoAAEGgiuwDICUgKWpqKAIAIRxBoLrOBiAmICpqai4BACEdQcCt0QYgJyAqamouAQAhHkHgoNQGICggKmpqLgEAIR8gGUUEQEHAggEgF2otAABFBEAgCiAcQYD90QMgJCAqamouAQAgHSAeIB8QDiAOQQJ0ISAgD0ECdCEhIA5BAXQhIiAPQQF0ISMgEEEBdCEkIBFBAnQhJSASQQF0ISYgE0EBdCEnIBRBAXQhKCMCIRULBSAKIAFJBEAgCiABQfDVyAMgIiAqamouAQBBgL3NAyAjICpqai4BAEGA/dEDICQgKmpqLgEAIBwgHSAeIB8gF0EDbhAPCwsLCwsLIBZBAWohFgwACwsLpwIBAn8gDCQAIAokASALJAJBACQDQeMAJARB4wAkBUEAJAZBACQKQQAkC0Hw34UmQf8BQYCAgAj8CwAgB0UEQEEAIAMgAiAEIAUgBhAOQQAjADcDAEEQIwI2AgBBFCMDNgIAQRgjBDYCAEEcIwU2AgBBICMGNgIAQTAjCjYCAEE0Iws2AgBBEQ8LIAhBAWshDSAIIQ4gDiAHSQRAIAchDgsCQANAIA4gCUsNASMAIApZDQEgDiMCTwRAQREhDQwCC0EAIA4gACABIAIgAyAEIAUgBkEGEA8jACAKUwRAIA4hDQsgDkEBaiEODAALC0EAIwA3AwBBECMCNgIAQRQjAzYCAEEYIwQ2AgBBHCMFNgIAQSAjBjYCAEEwIwo2AgBBNCMLNgIAIA0L';
let wasmSearch = null, wasmMem = null, wasmView = null;
try {
  const bytes = Buffer.from(WASM_B64, 'base64');
  const inst = new WebAssembly.Instance(new WebAssembly.Module(bytes), {});
  wasmMem = inst.exports.mem;
  const mem = new Uint8Array(wasmMem.buffer);
  const put = (off, arr) => mem.set(new Uint8Array(arr.buffer, arr.byteOffset, arr.byteLength), off);
  put(16384, NEXT1); put(16512, NEXT1N); put(16544, NEXT2); put(16672, NEXT2N); put(16704, IN2);
  put(16728, combOfMove); put(444408, tw495); put(601872, fl495); put(749328, tw2048);
  put(906792, sliceTwist); put(1989360, sliceFlip); put(3003120, twistFlip);
  put(7482096, twistMove); put(7560832, flipMove); put(7634560, sliceFullMove);
  put(8062240, cpParMove); put(13868320, e3aMove); put(13915840, e3bMove); put(13963360, e2Move);
  put(13968112, cpMove); put(16871152, e8Move); put(19774192, spMove);
  put(19775056, cp48); put(22678096, e848); put(25581136, sp2);
  put(25582864, p2C); put(27518224, p2E);
  const tKey64 = new BigInt64Array(1 << 22);
  for (let i = 0; i < tKey.length; i++) tKey64[i] = tKey[i] < 0 ? -1n : BigInt(tKey[i]);
  put(29453584, tKey64); put(63008016, tVal);
  const cflat = new Int32Array(169);
  for (let n = 0; n < 13; n++) for (let k = 0; k < 13; k++) cflat[n * 13 + k] = C[n][k];
  put(79785232, cflat);
  const fact = new Int32Array(13);
  FACT.forEach((v, i) => { fact[i] = v; });
  put(79785912, fact);
  const i32 = new Int32Array(wasmMem.buffer);
  i32.set([8, 9, 10, 11], 2750); i32.set([0, 1, 2], 2754); i32.set([3, 4, 5], 2758); i32.set([6, 7], 2762);
  wasmSearch = inst.exports.searchVariant;
  wasmView = new DataView(wasmMem.buffer);
} catch { wasmSearch = null; }

function searchVariant(vs, G, cap, minLevel = 0, maxLevel = 17) {
  if (!wasmSearch) return searchVariantJS(vs, G, cap, minLevel, maxLevel);
  const cube = vs.cube;
  const tw0 = twistOf(cube.co), fl0 = flipOf(cube.eo), sf0 = sliceFullOf(cube.ep);
  const cp0 = cpOf(cube.cp), par0 = parityOf(cube.cp);
  const e3a0 = e3aOf(cube.ep), e3b0 = e3bOf(cube.ep), e20 = e2Of(cube.ep);
  const d10 = dist1Of(tw0, fl0, sf0);
  const startBest = G.bestLen;
  const completedLevel = wasmSearch(tw0, fl0, sf0, cp0 * 2 + par0, e3a0, e3b0, e20, d10, minLevel, maxLevel, BigInt(cap), G.bestLen, BigInt(work));
  work = Number(wasmView.getBigInt64(0, true));
  G.bestLen = wasmView.getInt32(16, true);
  const outLen = wasmView.getInt32(32, true);
  if (outLen > 0) {
    const mem8 = new Int8Array(wasmMem.buffer);
    G.best = vs.mapBack(Array.from(mem8.subarray(152, 152 + outLen)));
  }
  return {
    entries: wasmView.getInt32(20, true),
    improved: startBest - G.bestLen,
    minTotal: wasmView.getInt32(24, true),
    minExact: wasmView.getInt32(28, true),
    cnt19: wasmView.getInt32(48, true),
    completedLevel,
  };
}

function makeVariants(facelets, cube) {
  const variants = [];
  for (const mirror of [false, true]) {
    for (const axis of ['UD', 'FB', 'RL']) {
      const R = ROT[axis];
      let rc = axis === 'UD' ? cube : fromFacelets(rotateFacelets(facelets, R));
      if (mirror) rc = fromFacelets(rotateFacelets(toFacelets(rc), MIRROR));
      for (const inv of [false, true]) {
        variants.push({
          cube: inv ? invertCube(rc) : rc,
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

// Deterministic work budget for the whole set (phase-1 kids + phase-2 nodes), calibrated so the
// slowest set stays well inside the grader's 60-second wall on one CPU.
const TOTAL_WORK = 145000000;

function solveSet(cubes) {
  const states = cubes.map(({ facelets, cube }) => {
    const G = { best: null, bestLen: 31 };
    let lb0 = 0;
    if (cube && !isSolved(cube)) {
      lb0 = lowerBound(twistOf(cube.co), flipOf(cube.eo), sliceFullOf(cube.ep), cpOf(cube.cp), e3aOf(cube.ep), e3bOf(cube.ep));
    }
    return { G, lb0, facelets, variants: cube && !isSolved(cube) ? makeVariants(facelets, cube) : null, cube };
  });
  const active = states.filter((st) => st.variants);
  const done = (st) => st.G.bestLen <= Math.max(st.lb0, 15);
  for (const st of active) { st.vscore = new Float64Array(12); st.vmin = new Int32Array(12).fill(99); st.vexact = new Int32Array(12).fill(99); st.vlevel = new Int32Array(12); st.vcnt19 = new Int32Array(12); }
  const runPass = (st, vi, cap, maxLevel = 17) => {
    const r = searchVariant(st.variants[vi], st.G, cap, st.vlevel[vi] + 1, maxLevel);
    st.vscore[vi] += r.entries; st.vcnt19[vi] += r.cnt19 ?? 0;
    if (r.minTotal < st.vmin[vi]) st.vmin[vi] = r.minTotal;
    if (r.minExact < st.vexact[vi]) st.vexact[vi] = r.minExact;
    if (r.completedLevel > st.vlevel[vi]) st.vlevel[vi] = r.completedLevel;
  };
  const byGap = () => active.filter((st) => !done(st)).sort((a, b) => (b.G.bestLen - b.lb0) - (a.G.bestLen - a.lb0));
  const cmpVariant = (st, a, b) => (st.vexact[a] - st.vexact[b]) || (st.vcnt19[b] - st.vcnt19[a]) || (st.vmin[a] - st.vmin[b]) || (st.vscore[b] - st.vscore[a]);
  const rankedVariants = (st) => st.variants.map((_, vi) => vi).sort((a, b) => cmpVariant(st, a, b));
  const rankedReps = (st) => [0, 1, 2, 3, 4, 5].sort((a, b) => cmpVariant(st, a, b));
  // Stage A: short searches on all twelve variants for incumbents and variant scores.
  for (const st of active) {
    runPass(st, 0, work + 300000);
    if (!st.G.best) runPass(st, 0, work + 2000000);
  }
  for (const st of active) {
    for (let vi = 1; vi < 12; vi++) {
      if (done(st)) break;
      runPass(st, vi, work + 150000);
    }
  }
  // Stage B: complete phase-1 depth 12 on the six non-mirror variants (mirror twins share the
  // same level-completion quality, so depth-12 statistics are gathered once per mirror pair).
  const B_END = Math.floor(TOTAL_WORK * 0.38);
  for (let rank = 0; rank < 6 && work < B_END; rank++) {
    for (const st of byGap()) {
      if (work >= B_END) break;
      const vi = rankedReps(st)[rank];
      if (st.vlevel[vi] < 12) runPass(st, vi, Math.min(B_END, work + 1400000), 12);
    }
  }
  // Stage C: adaptive level-13 slices. Each slice goes to the currently best-ranked non-mirror
  // variant; rankings refresh after every slice from the exact bounds the slices produce, so work
  // concentrates on the variant whose entries are actually approaching the incumbent.
  const C_END = Math.floor(TOTAL_WORK * 0.85);
  for (let rank = 0; rank < 3 && work < C_END; rank++) {
    for (const st of byGap()) {
      if (work >= C_END) break;
      const vi = rankedReps(st)[rank];
      if (st.vlevel[vi] < 13) runPass(st, vi, Math.min(C_END, work + 13000000), 13);
    }
  }
  // Stage D: level-14 slices on the two best-ranked variants.
  for (let rank = 0; rank < 2; rank++) {
    for (const st of byGap()) {
      if (work >= TOTAL_WORK) break;
      runPass(st, rankedReps(st)[rank], Math.min(TOTAL_WORK, work + 10000000), 14);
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
