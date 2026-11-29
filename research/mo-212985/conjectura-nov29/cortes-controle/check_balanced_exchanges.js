"use strict";

const assert = require("node:assert/strict");

const limit = 200000;
const modulus = 30;
const extraPrime = 7;
const t = 22226;
const b = 23487;
const p = 72701;

const triangular = n => n * (n + 1) / 2;
const mod = (n, m) => ((n % m) + m) % m;

function sieve(n) {
  const prime = new Uint8Array(n + 1).fill(1, 2);
  for (let q = 2; q * q <= n; q++) {
    if (!prime[q]) continue;
    for (let multiple = q * q; multiple <= n; multiple += q) prime[multiple] = 0;
  }
  return prime;
}

function prefixes(selected) {
  const sums = Array(selected.length).fill(0);
  const counts = Array(selected.length).fill(0);
  for (let n = 1; n < selected.length; n++) {
    sums[n] = sums[n - 1] + n * selected[n];
    counts[n] = counts[n - 1] + selected[n];
  }
  return { sums, counts };
}

function decompose(x, excess) {
  assert.equal(mod(excess, modulus), 0);
  let step = modulus * Math.floor((Math.floor(x / 10) - modulus) / modulus);
  if (step % extraPrime === 0) step -= modulus;
  assert(step > 0);
  step *= Math.sign(excess);

  const shifts = Array(Math.trunc(excess / step)).fill(step);
  const remainder = excess % step;
  if (remainder !== 0) {
    if (remainder % extraPrime === 0) shifts.push(modulus, remainder - modulus);
    else shifts.push(remainder);
  }
  assert.equal(shifts.reduce((total, shift) => total + shift, 0), excess);
  assert(shifts.every(shift => shift % modulus === 0 && shift % extraPrime !== 0 && Math.abs(shift) <= x / 10));
  return shifts;
}

const actual = sieve(limit);
const auxiliary = actual.slice();
const modifications = [];

function exchange(start, end, shift) {
  for (let a = Math.ceil(start); a <= end; a++) {
    const d = a + shift;
    if (!actual[a] || !auxiliary[a] || auxiliary[d] || d % extraPrime !== 0) continue;
    assert.equal(actual[d], 0);
    assert.equal(a % modulus, d % modulus);
    auxiliary[a] = 0;
    auxiliary[d] = 1;
    modifications.push({ removed: a, added: d });
    return;
  }
  throw new Error(`No unused exchange for shift ${shift} in [${start}, ${end}]`);
}

function balanceAt(x, excess) {
  const shifts = decompose(x, excess);
  for (const shift of shifts) {
    exchange(5 * x / 8, 3 * x / 4, shift);
    exchange(5 * x / 4, 11 * x / 8, -shift);
  }
  return shifts.length;
}

const target = triangular(t);
const before = prefixes(actual);
const excessC = triangular(b) - before.sums[b] - target;
const excessP = before.sums[p] - target;
assert.equal(excessC, 47310);
assert.equal(excessP, 71010);
assert.equal(actual[b], 0);
assert.equal(actual[p], 1);

const lowerPairs = balanceAt(b, excessC);
const upperPairs = balanceAt(p, -excessP);
const after = prefixes(auxiliary);

for (const [x, radius, sumDelta] of [[t, Math.floor(b / 16), excessC], [b, Math.floor(b / 8), excessC], [p, Math.floor(p / 8), -excessP]]) {
  for (let n = x - radius; n <= x + radius; n++) {
    assert.equal(actual[n], auxiliary[n]);
    assert.equal(before.counts[n], after.counts[n]);
    assert.equal(after.sums[n] - before.sums[n], sumDelta);
  }
}

for (let n = 0; n <= limit; n++) {
  const outside = [b, p].every(x => 40 * n < 21 * x || 40 * n > 59 * x);
  if (outside) {
    assert.equal(actual[n], auxiliary[n]);
    assert.equal(before.counts[n], after.counts[n]);
    assert.equal(before.sums[n], after.sums[n]);
  }
}

const residueCounts = (selected, x) => {
  const counts = Array(modulus).fill(0);
  for (let n = 1; n <= x; n++) counts[n % modulus] += selected[n];
  return counts;
};
for (const x of [t, b, p, limit]) {
  assert.deepEqual(residueCounts(actual, x), residueCounts(auxiliary, x));
  assert.equal(mod(before.sums[x], modulus), mod(after.sums[x], modulus));
}

assert.equal(triangular(b) - after.sums[b], target);
assert.equal(after.sums[p], target);
assert(triangular(b - 1) - after.sums[b - 1] < target);
assert(after.sums[p - 1] < target);

const upperSums = new Set();
const lowerSums = new Set();
for (let n = 1; n <= limit; n++) {
  if (auxiliary[n]) upperSums.add(after.sums[n]);
  else lowerSums.add(triangular(n) - after.sums[n]);
}
const lastValue = Math.min(after.sums[limit], triangular(limit) - after.sums[limit]);
const overlaps = [];
for (let n = 1; triangular(n) <= lastValue; n++) {
  const value = triangular(n);
  if (upperSums.has(value) && lowerSums.has(value)) overlaps.push(value);
}
assert.deepEqual(overlaps, [28, target]);

console.log(JSON.stringify({ target, lowerPairs, upperPairs, changedTerms: modifications.length * 2,
  firstChange: Math.min(...modifications.flatMap(({ removed, added }) => [removed, added])),
  t, b, p, lastValue, overlaps }, null, 2));
