// Independent arithmetic oracle for the f_3(m)=m, m<=11 bridge.
// Direct modulo enumeration is independent of the proof's lastMultiple formulas.
// Run with node checker.js. No disabled assertions or floating point weights.
'use strict';

function pop(x) {
  let n = 0;
  while (x) { x &= x - 1n; n++; }
  return n;
}
function requireTrue(condition, message) {
  if (!condition) throw new Error(message);
}

const stats = {
  windows: 0, subsets: 0, nonexceptional: 0, divBoundary: 0,
  strictDiv: 0, matches: 0, realChecks: 0,
};
let hash = 2166136261 >>> 0;
function mix(v) { hash = Math.imul(hash ^ (v >>> 0), 16777619) >>> 0; }

for (let N = 1; N <= 12; N++) {
  for (let k = 0; k <= 4 * N + 3; k++) {
    stats.windows++;
    const masks = [];
    for (let a = 1; a <= N; a++) {
      let q = 0n;
      for (let b = k + 1; b < k + 3 * N; b++) {
        if (b % a === 0) q |= 1n << BigInt(b - k - 1);
      }
      masks.push(q);
    }
    const sizes = new Uint8Array(1 << N);
    const unions = new Array(1 << N);
    unions[0] = 0n;
    const ml = (1n << BigInt(N)) - 1n;
    const mm = ml << BigInt(N);
    const mr = ml << BigInt(2 * N);
    for (let s = 1; s < (1 << N); s++) {
      const bit = s & -s;
      const i = 31 - Math.clz32(bit);
      const t = s ^ bit;
      sizes[s] = sizes[t] + 1;
      unions[s] = unions[t] | masks[i];
      if (sizes[s] > 11) continue;
      const size = sizes[s];
      const g = pop(unions[s]);
      const l = pop(unions[s] & ml);
      const m = pop(unions[s] & mm);
      const r = pop(unions[s] & mr);
      requireTrue(g >= size, `Hall: ${[N, k, s, size, g]}`);
      stats.subsets++;
      mix(N + k + s + g);
      if (!(s & (1 << (N - 1))) || k % N !== 0) {
        requireTrue(2 * size <= m * (l + r - 1) + 1,
          `extremal cuts: ${[N, k, s, size, l, m, r]}`);
        stats.nonexceptional++;
      } else {
        requireTrue(size <= m * (l - 1) + 1,
          `divisible endpoint: ${[N, k, s, size, l, m, r]}`);
        stats.divBoundary++;
        if (l >= 3) {
          requireTrue(size <= m * (l - 1),
            `strict boundary: ${[N, k, s, size, l, m, r]}`);
          stats.strictDiv++;
        }
      }
    }
  }
}

// Independently find actual representatives by augmenting paths.
let seed = 123456789;
function next() {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed;
}
for (let trial = 0; trial < 6000; trial++) {
  const N = 11 + next() % 190;
  const k = 1 + next() % 100000;
  const S = new Set();
  while (S.size < 11) S.add(1 + next() % N);
  const A = [...S].sort((a, b) => a - b);
  const adj = A.map(a => {
    const B = [];
    for (let b = k + 1; b < k + 3 * N; b++) if (b % a === 0) B.push(b);
    return B;
  });
  const owner = new Map();
  function visit(i, seen) {
    for (const b of adj[i]) {
      if (seen.has(b)) continue;
      seen.add(b);
      if (!owner.has(b) || visit(owner.get(b), seen)) {
        owner.set(b, i);
        return true;
      }
    }
    return false;
  }
  for (let i = 0; i < 11; i++) {
    requireTrue(visit(i, new Set()), `matching: ${[N, k, A]}`);
  }
  const chosen = new Array(11);
  for (const [b, i] of owner) chosen[i] = b;
  requireTrue(new Set(chosen).size === 11 &&
    chosen.every((b, i) => Number.isInteger(b) && b % A[i] === 0),
    'invalid matching certificate');
  stats.matches++;
  for (const [num, den] of [[0, 1], [1, 2], [6, 7]]) {
    for (const b of chosen) {
      requireTrue(den * k + num < den * b &&
        den * b < den * k + num + 3 * N * den,
        'strict rational endpoint transport');
    }
    stats.realChecks++;
  }
  mix(N + k + chosen.reduce((a, b) => a + b, 0));
}

// Removing the divisible-endpoint exception is invalid: the next N-multiple
// is exactly the forbidden right endpoint, even in the smallest positive case.
const endpointFalsifier = { N: 2, k: 2, a: 2, firstCut: [4, 6], successor: 8 };
requireTrue(endpointFalsifier.successor ===
  endpointFalsifier.k + 3 * endpointFalsifier.N, 'endpoint fixture');
requireTrue(!(endpointFalsifier.successor <
  endpointFalsifier.k + 3 * endpointFalsifier.N), 'strict endpoint mutation');

// Product capacities alone allow the 3/4/3 deficient profile. They do not
// include the required successor of the abstract first-cut edge (1,7).
const closureFalsifier = { L: [1, 2, 3], M: [4, 5, 6, 7], R: [8, 9, 10] };
requireTrue(11 <= 3 * 4 && 11 <= 4 * 3 && 3 + 4 + 3 < 11,
  'count-only fixture');
requireTrue(![...closureFalsifier.L, ...closureFalsifier.M,
  ...closureFalsifier.R].includes(2 * 7 - 1), 'missing successor fixture');

// The regular inequality is false in the smallest exceptional actual window.
const singletonFalsifier = { N: 1, k: 1, S: [1] };
const singletonG = [];
for (let b = 2; b < 4; b++) {
  if (singletonFalsifier.S.some(a => b % a === 0)) singletonG.push(b);
}
const singletonL = singletonG.filter(b => b <= 2).length;
const singletonM = singletonG.filter(b => 2 < b && b <= 3).length;
const singletonR = singletonG.filter(b => 3 < b).length;
requireTrue(singletonG.join(',') === '2,3', 'singleton strict neighborhood');
requireTrue(2 * singletonFalsifier.S.length >
  singletonM * (singletonL + singletonR - 1) + 1,
  'regular inequality requires its endpoint hypothesis');

// Generic boundary-capacity hypothesis deletion controls. Both retain the
// ordered partition, the top-column restriction, and the sharp count 7.
function boundaryEdges(L, M, p, q) {
  return L.filter(x => x !== p).flatMap(x =>
    M.filter(y => y !== q).map(y => [x, y]))
    .concat(M.map(y => [p, y]));
}
function checkBoundaryFrame(L, M, p, q, E) {
  requireTrue(Math.max(...L) === p && Math.max(...M) === q &&
    p < Math.min(...M), 'boundary control order');
  requireTrue(E.every(([x, y]) => L.includes(x) && M.includes(y) &&
    (y !== q || x === p)), 'boundary control incidence and top column');
  requireTrue(new Set(E.map(([x, y]) => `${x},${y}`)).size === E.length,
    'boundary control distinct edges');
  requireTrue(E.length === (L.length - 1) * (M.length - 1) + L.length,
    'boundary control sharp capacity');
}
const gapDeletion = { L: [7, 8, 10], M: [12, 13, 20], p: 10, q: 20 };
const gapEdges = boundaryEdges(gapDeletion.L, gapDeletion.M,
  gapDeletion.p, gapDeletion.q);
checkBoundaryFrame(gapDeletion.L, gapDeletion.M,
  gapDeletion.p, gapDeletion.q, gapEdges);
requireTrue(gapEdges.filter(([x, y]) => x === gapDeletion.p && y !== gapDeletion.q)
  .every(([, y]) => gapDeletion.L.includes(2 * gapDeletion.p - y)),
  'gap deletion retains predecessor closure');
requireTrue(new Set(gapEdges.map(([x, y]) => y - x)).size < gapEdges.length,
  'gap uniqueness deletion must be detected');
requireTrue(12 - 7 === 13 - 8, 'crossed repeated gap fixture');

const predecessorDeletion = {
  L: [0, 1, 10], M: [11, 14, 19], p: 10, q: 19,
};
const predecessorEdges = boundaryEdges(predecessorDeletion.L,
  predecessorDeletion.M, predecessorDeletion.p, predecessorDeletion.q);
checkBoundaryFrame(predecessorDeletion.L, predecessorDeletion.M,
  predecessorDeletion.p, predecessorDeletion.q, predecessorEdges);
requireTrue(new Set(predecessorEdges.map(([x, y]) => y - x)).size ===
  predecessorEdges.length, 'predecessor deletion retains unique gaps');
requireTrue(predecessorEdges.filter(([x, y]) =>
  x === predecessorDeletion.p && y !== predecessorDeletion.q)
  .some(([, y]) => !predecessorDeletion.L.includes(2 * predecessorDeletion.p - y)),
  'predecessor closure deletion must be detected');

requireTrue(hash.toString(16) === '47c50a36', 'deterministic replay checksum');
console.log(JSON.stringify({ status: 'PASS', stats,
  checksum: hash.toString(16), endpointFalsifier, closureFalsifier,
  singletonFalsifier, gapDeletion, predecessorDeletion }));
