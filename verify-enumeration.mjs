// SPDX-License-Identifier: MIT
import assert from "node:assert/strict";
import { freemem } from "node:os";

const minimumFree = 384 * 1024 * 1024;
if (freemem() < minimumFree) throw new Error("Insufficient free memory for independent enumeration.");
const stopAt = Date.now() + 18000;
const deadline = () => {
  if (Date.now() > stopAt) throw new Error("Independent enumeration exceeded its time budget.");
};
const bit = (i) => 1 << i;
const root = bit(0);
const vertex = (i, j) => bit(1 + 5 * i + j);
const pop = (mask) => {
  let n = 0;
  while (mask) {
    mask &= mask - 1;
    n++;
  }
  return n;
};
const eachSubset = function* (mask) {
  for (let s = mask; ; s = (s - 1) & mask) {
    yield s;
    if (!s) break;
  }
};
const isIntersecting = (items) =>
  items.every((a, i) => a !== 0 && items.every((b, j) => j >= i || (a & b)));

function rawGraph(m, hasRoot) {
  const size = 1 + 5 * m;
  const universe = (bit(size) - 1) ^ (hasRoot ? 0 : root);
  const neighbors = Array(size).fill(0);
  const connect = (a, b) => {
    neighbors[a] |= bit(b);
    neighbors[b] |= bit(a);
  };
  for (let i = 0; i < m; i++) {
    const a = 1 + 5 * i;
    if (hasRoot) connect(0, a);
    for (let j = 0; j < 4; j++) connect(a + j, a + j + 1);
  }
  const ranks = Array.from({ length: 1 + size }, () => []);
  let minimumMaximal = size;
  function enumerate(i, mask, covered, rank) {
    if (i === size) {
      ranks[rank].push(mask);
      if (covered === universe) minimumMaximal = Math.min(minimumMaximal, rank);
      return;
    }
    const here = bit(i);
    enumerate(i + 1, mask, covered, rank);
    if ((universe & here) && !(covered & here))
      enumerate(i + 1, mask | here, covered | here | neighbors[i], rank + 1);
  }
  enumerate(0, 0, 0, 0);
  return { ranks, minimumMaximal, size: size - Number(!hasRoot) };
}

function multiply(a, b) {
  const c = Array(a.length + b.length - 1).fill(0);
  for (const [i, x] of a.entries()) {
    for (const [j, y] of b.entries()) c[i + j] += x * y;
  }
  return c;
}
function power(p, e) {
  let q = [1];
  while (e-- > 0) q = multiply(q, p);
  return q;
}
function pathPoly(n) {
  if (n === 0) return [1];
  if (n === 1) return [1, 1];
  const q = pathPoly(n - 1);
  for (const [i, a] of pathPoly(n - 2).entries()) q[i + 1] = (q[i + 1] ?? 0) + a;
  return q;
}
const coefficient = (p, k) => p[k] ?? 0;
function choose(n, k) {
  if (k < 0 || k > n) return 0;
  let c = 1;
  for (let j = 1; j <= k; j++) {
    c = c * (n - j + 1) / j;
  }
  assert(Number.isSafeInteger(c));
  return c;
}

function projection(m, mask) {
  let p = 0;
  for (let i = 0; i < m; i++) {
    const a = vertex(i, 0), b = vertex(i, 1), c = vertex(i, 2), leaf = vertex(i, 4);
    if (mask & (mask & root ? b : a)) p |= a;
    p |= mask & (c | leaf);
  }
  return p;
}
function w(m, r, p, rooted) {
  let b = 0, d = 0;
  for (let i = 0; i < m; i++) {
    const a = vertex(i, 0), c = vertex(i, 2), leaf = vertex(i, 4);
    if (rooted && (p & (a | c)) === (a | c)) return 0;
    b += Number(!(p & (a | c)));
    d += Number(!(p & (c | leaf)));
  }
  return rooted ? choose(d, r - 1 - pop(p)) : choose(b + d, r - pop(p));
}
function arms(m) {
  let end = 0, middle = 0;
  for (let i = 0; i < m; i++) {
    end |= vertex(i, 0) | vertex(i, 4);
    middle |= vertex(i, 2);
  }
  return { end, middle, base: end | middle };
}
function endpointPolynomial(m, p, rooted) {
  let q = [1];
  for (let i = 0; i < m; i++) {
    const count = pop(p & (vertex(i, 0) | vertex(i, 4)));
    const local = rooted ? [[1, 2], [1, 1], [1]][count] : pathPoly(3 - count);
    q = multiply(q, local);
  }
  return q;
}
function weightedErase(m, r, p, erased) {
  let weight = 0;
  for (const s of eachSubset(erased)) weight += w(m, r, p | s, false);
  return weight;
}

function exactMaximum(items, least, n, r) {
  // For a family with no common vertex, fix a member S and a member F_x
  // avoiding each x in S. Every counted set in the subfamily containing x
  // has at least one of the r vertices of F_x, hence at most
  // r * binom(n-2,r-2) sets per x. This crude upper bound is only an
  // early exit; otherwise the bitset maximum-clique search is exact.
  if (r === 1) return Number(items.length > 0);
  if (r * r * choose(n - 2, r - 2) <= least) return least;

  const masks = items.map((_) => 0n);
  const flags = items.map((_, i) => 1n << BigInt(i));
  for (let i = 0; i < items.length; i++) {
    for (let j = 0; j < i; j++) {
      if (items[i] & items[j]) {
        masks[i] |= flags[j];
        masks[j] |= flags[i];
      }
    }
  }
  let best = least, calls = 0;
  const minBit = (bits) => {
    for (let i = 0; i < flags.length; i++) if (bits & flags[i]) return i;
    throw new Error("empty bitset");
  };
  function expand(bits, size) {
    if (!(++calls % 256)) deadline();
    if (!bits) {
      best = Math.max(best, size);
      return;
    }
    const ordering = [], bounds = [];
    let left = bits, color = 0;
    while (left) {
      color++;
      let independent = left;
      while (independent) {
        const i = minBit(independent);
        ordering.push(i);
        bounds.push(color);
        left &= ~flags[i];
        independent &= ~flags[i] & ~masks[i];
      }
    }
    for (let k = ordering.length - 1; k >= 0; k--) {
      if (size + bounds[k] <= best) return;
      const i = ordering[k];
      expand(bits & masks[i], size + 1);
      bits &= ~flags[i];
    }
  }
  expand((1n << BigInt(items.length)) - 1n, 0);
  return best;
}

let ranksChecked = 0, exactChecks = 0, fibres = 0, endpointFibres = 0;
let swaps = 0, deletions = 0, conflictCases = 0;
const starBoundary = [];
for (let m = 1; m <= 4; m++) {
  const { end, middle, base } = arms(m);
  const spider = rawGraph(m, true);
  const forest = rawGraph(m, false);
  assert.equal(spider.minimumMaximal, 2 * m);
  assert.equal(forest.minimumMaximal, 2 * m);
  const firstLeaf = vertex(0, 4);
  const p0 = multiply(pathPoly(3), power(pathPoly(5), m - 1));
  const p1 = multiply(pathPoly(2), power(pathPoly(4), m - 1));
  for (let r = 1; r <= m; r++) {
    deadline();
    ranksChecked += 2;
    const forestStar = forest.ranks[r].filter((s) => s & firstLeaf).length;
    const rootedStar = spider.ranks[r].filter((s) => (s & (firstLeaf | root)) === (firstLeaf | root)).length;
    const star = spider.ranks[r].filter((s) => s & firstLeaf).length;
    assert.equal(forestStar, coefficient(p0, r - 1));
    assert.equal(rootedStar, coefficient(p1, r - 2));
    assert.equal(star, forestStar + rootedStar);
    if (r === m) starBoundary.push([m, star, forestStar]);
    if (m <= 3) {
      for (const [g, known] of [[spider, star], [forest, forestStar]]) {
        const maxStar = Math.max(...Array.from({ length: 1 + 5 * m }, (_, v) =>
          g.ranks[r].filter((s) => s & bit(v)).length));
        assert.equal(maxStar, known);
        assert.equal(exactMaximum(g.ranks[r], maxStar, g.size, r), known);
        exactChecks++;
      }
    }
    const proj = [new Map(), new Map()];
    const endpoints = [new Map(), new Map()];
    for (const set of spider.ranks[r]) {
      const t = Number(Boolean(set & root));
      const p = projection(m, set);
      proj[t].set(p, (proj[t].get(p) ?? 0) + 1);
      endpoints[t].set(p & end, (endpoints[t].get(p & end) ?? 0) + 1);
    }
    for (const p of eachSubset(base)) {
      for (const b of [false, true]) {
        assert.equal(w(m, r, p, b), proj[Number(b)].get(p) ?? 0);
        fibres++;
      }
      const rooted = w(m, r, p, true);
      if (rooted) {
        for (const v of eachSubset(end & ~p)) if (pop(v) === 1) {
          assert(w(m, r, p | v, false) >= rooted);
          swaps++;
        }
        for (let i = 0; i < m; i++) {
          const c = vertex(i, 2), a = vertex(i, 0);
          if (p & c) {
            assert(!(p & a));
            assert(w(m, r, (p ^ c) | a, true) >= rooted);
            swaps++;
          }
        }
      }
    }
    for (const p of eachSubset(end)) {
      for (const b of [false, true]) {
        const k = r - Number(b) - pop(p);
        assert.equal(coefficient(endpointPolynomial(m, p, b), k), endpoints[Number(b)].get(p) ?? 0);
        endpointFibres++;
      }
    }

    for (const erased of eachSubset(middle)) {
      const lifted = new Map(Array.from(eachSubset(base & ~erased),
        (p) => [p, weightedErase(m, r, p, erased)]));
      for (let i = 0; i < m; i++) {
        const c = vertex(i, 2), a = vertex(i, 0), leaf = vertex(i, 4);
        if (erased & c) continue;
        const eligible = [];
        for (const [p, weight] of lifted) {
          if (!(p & c) || !weight) continue;
          eligible.push(p);
          assert(lifted.get(p ^ c) > weight);
          deletions++;
          for (const v of [a, leaf]) if (!(p & v)) {
            assert(lifted.get((p ^ c) | v) >= weight);
            swaps++;
          }
        }
        if (m > 3) continue;
        for (const [x, p] of eligible.entries()) {
          for (const q of eligible.slice(x + 1)) {
            if ((p ^ c) & (q ^ c)) continue;
            const closed = new Set([p, q]);
            for (const s of [p, q]) {
              for (const v of [a, leaf]) if (!(s & v)) closed.add((s ^ c) | v);
            }
            if (!isIntersecting(Array.from(closed))) continue;
            assert.equal((p | q) & (a | leaf), a | leaf);
            assert.notEqual(Boolean(p & leaf), Boolean(q & leaf));
            const [heavy, light] = lifted.get(p) >= lifted.get(q) ? [p, q] : [q, p];
            assert(!closed.has(heavy ^ c));
            closed.delete(light);
            closed.add(heavy ^ c);
            assert(isIntersecting(Array.from(closed)));
            assert(lifted.get(heavy ^ c) > lifted.get(light));
            conflictCases++;
          }
        }
      }
    }
  }
}
{
  // Both disjoint centre-free traces use all three arms jointly.
  const m = 3, r = 3;
  const p = vertex(1, 4) | vertex(2, 0);
  const q = vertex(0, 4) | vertex(2, 4);
  const v = vertex(0, 0);
  assert.equal(p & q, 0);
  assert.equal(p & v, 0);
  assert.equal(q & v, 0);
  for (let i = 0; i < m; i++) {
    assert((p | q) & (vertex(i, 0) | vertex(i, 2) | vertex(i, 4)));
  }
  assert.equal(w(m, r, p, true), 1);
  assert.equal(w(m, r, q, true), 1);
  assert.equal(w(m, r, p | v, false), 1);
  assert.equal((p | v) & (q | root), 0);
}
{
  // Beyond r <= m, a stable weighted projected family can lose intersection
  // on deleting the centre, and the strict w0 deletion can fail. These are
  // negative controls for the method, not counterexamples to the graph bound.
  const a = vertex(0, 0), c = vertex(0, 2), leaf = vertex(0, 4);
  const family = [root | a, root | leaf, a | leaf];
  assert(isIntersecting(family));
  assert(family.every((s) => w(1, 2, s & ~root, Boolean(s & root)) > 0));
  for (const s of family.filter((t) => t & root)) {
    for (const v of [a, leaf]) if (!(s & v)) {
      assert(family.includes((s ^ root) | v), "cross-centre stability");
    }
  }
  assert(!isIntersecting(Array.from(new Set(family.map((s) => s & ~root)))));
  assert.equal(w(1, 2, a | c, false), 1);
  assert.equal(w(1, 2, a, false), 1, "deleting c need not gain weight outside the range");
}
assert(conflictCases > 0, "test cases exercise a genuine conflict edge");
console.log("PASS: independent depth-five raw-graph enumeration (finite controls, not a proof).");
console.log("Rank-r=m star sizes (m, spider, disjoint mP5): " + JSON.stringify(starBoundary));
console.log(JSON.stringify({ minimumMaximalChecks: 8, ranksChecked, exactChecks, fibres,
  endpointFibres, swaps, deletions, conflictCases, allArmsOccupiedControl: 1, outOfRangeMethodControls: 2 }));
