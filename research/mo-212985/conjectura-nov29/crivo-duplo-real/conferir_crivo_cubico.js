"use strict";

const assert = require("node:assert/strict");

const limit = 200_000;
const modulus = 30;
const t = 22_226;
const b = 23_487;
const p = 72_701;
const triangular = n => n * (n + 1) / 2;

const bands = [
  { center: b, lower: 21, upper: 34, shift: 47_310, exchanges: [
    [12401, 19, 23, 43], [12391, 17, 29, 37], [12457, 19, 23, 41],
    [12379, 17, 19, 53], [12491, 19, 29, 31], [12343, 17, 23, 43],
    [12479, 19, 23, 37], [12611, 17, 23, 41], [12373, 17, 29, 31],
    [12421, 17, 19, 47], [12487, 17, 23, 37], [12497, 19, 23, 31],
  ] },
  { center: b, lower: 46, upper: 59, shift: -47_310, exchanges: [
    [34607, 23, 29, 41], [34613, 19, 31, 47], [34591, 23, 29, 43],
    [34583, 19, 37, 41], [34603, 19, 29, 53], [34543, 23, 31, 41],
    [34589, 19, 23, 67], [34499, 23, 31, 43], [32939, 23, 29, 47],
  ] },
  { center: p, lower: 21, upper: 34, shift: -71_010, exchanges: [
    [61757, 29, 31, 43], [61723, 29, 31, 47], [61603, 29, 37, 41],
    [60091, 31, 37, 43], [47087, 31, 37, 41],
  ] },
  { center: p, lower: 46, upper: 59, shift: 71_010, exchanges: [
    [83653, 43, 47, 53], [83617, 41, 43, 59], [83621, 41, 47, 53],
    [84859, 41, 43, 53], [84263, 37, 43, 53],
  ] },
];

function sieve(n) {
  const isPrime = new Uint8Array(n + 1).fill(1, 2);
  for (let q = 2; q * q <= n; q++) {
    if (isPrime[q]) {
      for (let m = q * q; m <= n; m += q) isPrime[m] = 0;
    }
  }
  return isPrime;
}

function prefixes(selected) {
  const sums = new Float64Array(selected.length);
  const counts = new Int32Array(selected.length);
  for (let n = 1; n < selected.length; n++) {
    sums[n] = sums[n - 1] + selected[n] * n;
    counts[n] = counts[n - 1] + selected[n];
  }
  return { sums, counts };
}

function mobiusValues(primes) {
  const mu = new Int8Array(limit + 1).fill(1, 1);
  for (const q of primes) {
    for (let m = q; m <= limit; m += q) mu[m] *= -1;
    for (let m = q * q; m <= limit; m += q * q) mu[m] = 0;
  }
  return mu;
}

function roughWeights(x, smallPrimes, mu) {
  const divisors = [1];
  for (const q of smallPrimes) {
    for (const d of divisors.slice()) divisors.push(q * d);
  }
  const phi = y => divisors.reduce((sum, d) => {
    return d <= y ? sum + mu[d] * d * triangular(Math.floor(y / d)) : sum;
  }, 0);
  const isRough = n => smallPrimes.every(q => n % q !== 0);
  const signedPrefixes = new Float64Array(x + 1);
  for (let n = 1; n <= x; n++) {
    signedPrefixes[n] = signedPrefixes[n - 1] + (isRough(n) ? n * mu[n] : 0);
  }
  let liouville = 0;
  let squarefree = 0;
  for (let a = 1; a * a <= x; a++) {
    if (!isRough(a)) continue;
    const square = a * a;
    const quotient = Math.floor(x / square);
    liouville += square * signedPrefixes[quotient];
    squarefree += mu[a] * square * phi(quotient);
  }
  const liouvilleOdd = phi(x) - liouville;
  const mobiusNegative = squarefree - signedPrefixes[x];
  assert.equal(liouvilleOdd % 2, 0);
  assert.equal(mobiusNegative % 2, 0);
  return { liouvilleOdd: liouvilleOdd / 2, mobiusNegative: mobiusNegative / 2 };
}

function tripleWeights(x, z, selected, sums) {
  let withMultiplicity = 0;
  let distinct = 0;
  for (let a = z + 1; a ** 3 <= x; a++) {
    if (!selected[a]) continue;
    for (let d = a; a * d * d <= x; d++) {
      if (!selected[d]) continue;
      const top = sums[Math.floor(x / (a * d))];
      withMultiplicity += a * d * (top - sums[d - 1]);
      if (a < d) distinct += a * d * (top - sums[d]);
    }
  }
  return { withMultiplicity, distinct };
}

const actual = sieve(limit);
const auxiliary = actual.slice();
const primes = Array.from(actual.keys()).filter(n => actual[n]);
const mu = mobiusValues(primes);
const seen = new Set();
for (const { center, lower, upper, shift, exchanges } of bands) {
  const inBand = n => lower * center <= 40 * n && 40 * n <= upper * center;
  let totalShift = 0;
  for (const [deleted, r, s, q] of exchanges) {
    const added = r * s * q;
    assert(inBand(deleted) && inBand(added));
    assert(!seen.has(deleted) && !seen.has(added));
    assert(actual[deleted] && !actual[added]);
    assert(r < s && s < q && actual[r] && actual[s] && actual[q]);
    assert.equal(mu[added], -1);
    assert(125 * r ** 3 > 27 * added);
    assert.equal(added % modulus, deleted % modulus);
    auxiliary[deleted] = 0;
    auxiliary[added] = 1;
    seen.add(deleted);
    seen.add(added);
    totalShift += added - deleted;
  }
  assert.equal(totalShift, shift);
}

const before = prefixes(actual);
const after = prefixes(auxiliary);
for (const [x, radius, shift] of [[t, b / 16, 47_310], [b, b / 8, 47_310], [p, p / 8, -71_010]]) {
  for (let n = x - Math.floor(radius); n <= x + radius; n++) {
    assert.equal(actual[n], auxiliary[n]);
    assert.equal(before.counts[n], after.counts[n]);
    assert.equal(after.sums[n] - before.sums[n], shift);
  }
}
for (let n = 1; n <= limit; n++) {
  const outside = [b, p].every(x => 40 * n < 21 * x || 40 * n > 59 * x);
  if (outside) {
    assert.equal(before.counts[n], after.counts[n]);
    assert.equal(before.sums[n], after.sums[n]);
  }
}

const target = triangular(t);
assert(!auxiliary[b] && auxiliary[p]);
assert.equal(triangular(b) - after.sums[b], target);
assert.equal(after.sums[p], target);
const up = new Set();
const down = new Set();
for (let n = 1; n <= limit; n++) {
  if (auxiliary[n]) up.add(after.sums[n]);
  else down.add(triangular(n) - after.sums[n]);
}
const overlaps = [];
const lastValue = Math.min(after.sums[limit], triangular(limit) - after.sums[limit]);
for (let index = 1; triangular(index) <= lastValue; index++) {
  const value = triangular(index);
  if (up.has(value) && down.has(value)) overlaps.push(value);
}
assert.deepEqual(overlaps, [28, target]);

const checks = [b, p].map((x, index) => {
  const z = Math.floor(Math.cbrt(x) / 2);
  assert((z + 1) ** 5 > x);
  assert(Math.floor(x / (z + 1) ** 2) < Math.min(...seen));
  const rough = roughWeights(x, primes.filter(q => q <= z), mu);
  const correction = tripleWeights(x, z, auxiliary, after.sums);
  const reconstructed = after.sums[z] + rough.liouvilleOdd - correction.withMultiplicity;
  const reconstructedFromMobius = after.sums[z] + rough.mobiusNegative - correction.distinct;
  const defect = reconstructed - after.sums[x];
  assert.equal(reconstructed, before.sums[x]);
  assert.equal(reconstructedFromMobius, before.sums[x]);
  assert.equal(defect, [-47_310, 71_010][index]);
  return { x, z, smallPrefix: after.sums[z], rough, correction, reconstructed, defect };
});

const jointDefect = checks[0].defect + checks[1].defect;
assert.equal(jointDefect, 23_700);
console.log(JSON.stringify({ target, changedTerms: seen.size, lastValue, overlaps, checks, jointDefect }, null, 2));
