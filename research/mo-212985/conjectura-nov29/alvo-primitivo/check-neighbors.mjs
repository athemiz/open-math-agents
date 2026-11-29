import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const catalogPath = process.argv[2] ?? new URL('../../cobertura_36t.json', import.meta.url);
const rows = JSON.parse(readFileSync(catalogPath, 'utf8')).all_triangular_nonprime_pairs;
const maxLag = 96;
const smallLimit = 9_240_000;

function sieveThrough(limit) {
  const composite = new Uint8Array(limit + 1);
  composite[0] = composite[1] = 1;
  for (let q = 2; q * q <= limit; q++) {
    if (composite[q]) continue;
    for (let n = q * q; n <= limit; n += q) composite[n] = 1;
  }
  return composite;
}

const anchorComposite = sieveThrough(smallLimit);
const largestPrime = Math.max(...rows.map(row => row.UpperPrime));
const baseLimit = Math.ceil(Math.sqrt(largestPrime)) + 1024;
assert(largestPrime + 131_072 < Number.MAX_SAFE_INTEGER);
assert((largestPrime + 131_072) < baseLimit * baseLimit);
const baseComposite = sieveThrough(baseLimit);
const basePrimes = [];
for (let q = 2; q <= baseLimit; q++) if (!baseComposite[q]) basePrimes.push(q);

function neighborhood(p) {
  for (let radius = 512; radius <= 131_072; radius *= 2) {
    const lo = Math.max(2, p - radius);
    const hi = p + radius;
    const composite = new Uint8Array(hi - lo + 1);
    for (const q of basePrimes) {
      if (q * q > hi) break;
      for (let n = Math.max(q * q, Math.ceil(lo / q) * q); n <= hi; n += q) {
        composite[n - lo] = 1;
      }
    }
    const primes = [];
    for (let n = lo; n <= hi; n++) if (!composite[n - lo]) primes.push(n);
    const center = primes.indexOf(p);
    assert(center >= 0, `composite upper cutoff ${p}`);
    if ((lo === 2 || center >= maxLag) && primes.length - center - 1 >= maxLag) {
      return { primes, center };
    }
  }
  throw new Error(`Could not bracket enough neighbors around ${p}`);
}

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function abs(n) {
  return n < 0n ? -n : n;
}

const independentAnchors = new Map();
const wanted = new Set(rows.flatMap(row => [row.Endpoint, row.UpperPrime]).filter(n => n <= smallLimit));
const smallPrimes = [];
const smallPrefixes = [];
let smallSum = 0;
for (let n = 1; n <= smallLimit; n++) {
  if (!anchorComposite[n]) {
    smallSum += n;
    smallPrimes.push(n);
    smallPrefixes.push(smallSum);
  }
  if (wanted.has(n)) independentAnchors.set(n, BigInt(smallSum));
}

function probesFor(row) {
  const { Endpoint: b, Index: t, Sum, UpperPrime: p, Below, Above } = row;
  const target = BigInt(Sum);
  const crossing = target + BigInt(Above);
  const T = n => BigInt(n) * BigInt(n + 1) / 2n;
  const u = T(b) - target;
  const h = BigInt(b - t);
  const J = BigInt(b + t + 1);
  assert.equal(T(t), target);
  assert.equal(h * J, 2n * u);
  assert.equal(Below + Above, p);
  if (independentAnchors.has(p)) assert.equal(crossing, independentAnchors.get(p));
  if (independentAnchors.has(b)) {
    assert.equal(u, independentAnchors.get(b));
    assert.equal(anchorComposite[b], 1);
  }

  const { primes, center } = neighborhood(p);
  const offsets = new Map();
  let previous = crossing;
  let next = crossing;
  for (let k = 1; k <= maxLag; k++) {
    if (center - k >= 0) {
      previous -= BigInt(primes[center - k + 1]);
      offsets.set(-k, previous);
    }
    next += BigInt(primes[center + k]);
    offsets.set(k, next);
  }

  const labels = [];
  for (const [k, prefix] of offsets) {
    const size = BigInt(Math.abs(k));
    for (const side of [0, 1]) {
      const raw = BigInt(t + side);
      const divisor = gcd(raw / gcd(raw, 2n), prefix);
      if (divisor <= 1n) continue;
      labels.push({ k, side, divisor, cofactor: raw / divisor, size, raw,
        localSum: abs(prefix - crossing), prime: primes[center + k], prefix });
    }
  }

  const byRank = labels.sort((a, b) => a.k - b.k || a.side - b.side);
  const oneFactorReturns = byRank.filter(label => label.cofactor <= 2n && label.size <= 24n);
  const pairRejects = [];
  let testedPairs = 0;
  for (const [index, left] of byRank.entries()) {
    for (const right of byRank.slice(index + 1)) {
      if (left.k === right.k) continue;
      testedPairs++;
      const difference = right.localSum * left.size * left.raw - left.localSum * right.size * right.raw;
      const numeratorMultiple = gcd(right.divisor * left.size * left.raw, left.divisor * right.size * right.raw);
      const strictRationalGap = abs(difference) > 0n && abs(difference) < numeratorMultiple;
      if (strictRationalGap) pairRejects.push({ left, right, difference, numeratorMultiple });
    }
  }

  const singleExactFactors = byRank.filter(label => label.localSum % label.divisor !== 0n);
  if (Above === 0) {
    assert.equal(pairRejects.length, 0);
    assert.equal(singleExactFactors.length, 0);
  }
  return {
    b, t, p, target, primitive: gcd(h, J) === 1n, overshoot: Above,
    anchorsResieved: independentAnchors.has(b) && independentAnchors.has(p),
    nontrivialLabels: labels.length,
    immediateNeighborLabels: labels.filter(label => label.size === 1n).length,
    oneFactorReturns,
    testedPairs,
    pairRejectCount: pairRejects.length,
    pairRejects,
    singleNeighborMismatch: singleExactFactors.length > 0,
  };
}

const result = rows.map(probesFor);
for (const endpoint of [34, 160, 1575]) {
  const row = result.find(record => record.b === endpoint);
  if (row) assert(row.pairRejects.some(({left, right}) => left.k === -1 && right.k === 1));
}

function gcdSmall(a, b) {
  while (b !== 0) [a, b] = [b, a % b];
  return a;
}

function findPairExclusions() {
  const examples = {};
  let center = 0;
  for (let t = 8; t <= 50_000; t++) {
    const target = t * (t + 1) / 2;
    while (smallPrefixes[center] < target) center++;
    const p = smallPrimes[center];
    const labels = [];
    for (let k = -24; k <= 24; k++) {
      if (k === 0 || center + k < 0) continue;
      const prefix = smallPrefixes[center + k];
      for (const side of [0, 1]) {
        const raw = t + side;
        const divisor = gcdSmall(raw / gcdSmall(raw, 2), prefix);
        if (divisor > 1) labels.push({ k, side, raw, divisor, prefix,
          prime: smallPrimes[center + k], localSum: Math.abs(prefix - smallPrefixes[center]) });
      }
    }
    for (const [index, left] of labels.entries()) {
      for (const right of labels.slice(index + 1)) {
        if (left.k === right.k) continue;
        const kind = `sides_${left.side}${right.side}`;
        const fullFactors = left.side !== right.side &&
          left.divisor === left.raw / gcdSmall(left.raw, 2) &&
          right.divisor === right.raw / gcdSmall(right.raw, 2) && left.divisor * right.divisor > p;
        const fullFactorsAt53 = fullFactors && t === 53 && left.k === -4 && right.k === -3;
        if (kind in examples && (!fullFactors || 'fullFactors' in examples) && !fullFactorsAt53) continue;
        const leftWeight = Math.abs(left.k) * left.raw;
        const rightWeight = Math.abs(right.k) * right.raw;
        const difference = leftWeight * right.localSum - rightWeight * left.localSum;
        const numeratorMultiple = gcdSmall(leftWeight * right.divisor, rightWeight * left.divisor);
        if (difference === 0 || Math.abs(difference) >= numeratorMultiple) continue;
        const localPrimes = smallPrimes.slice(center + Math.min(left.k + 1, 0), center + Math.max(right.k, 0) + 1);
        const example = { t, target, p, left, right, difference, numeratorMultiple, localPrimes };
        if (!(kind in examples)) examples[kind] = example;
        if (fullFactors && !('fullFactors' in examples)) examples.fullFactors = example;
        if (fullFactorsAt53) examples.fullFactorsAt53 = example;
      }
    }
    if (Object.keys(examples).length === 6) break;
  }
  return examples;
}

const examples = findPairExclusions();
assert.equal(examples.fullFactorsAt53?.t, 53);
assert.equal(examples.fullFactorsAt53.p, 109);
assert.equal(examples.fullFactorsAt53.difference, -412);
assert.equal(examples.fullFactorsAt53.numeratorMultiple, 2862);
const catalogTotals = {
  rows: result.length,
  primitiveRows: result.filter(row => row.primitive).length,
  resievedAnchors: result.filter(row => row.anchorsResieved).length,
  labels: result.reduce((total, row) => total + row.nontrivialLabels, 0),
  immediateNeighborLabels: result.reduce((total, row) => total + row.immediateNeighborLabels, 0),
  testedPairs: result.reduce((total, row) => total + row.testedPairs, 0),
  rejectedPairs: result.reduce((total, row) => total + row.pairRejectCount, 0),
  rejectedLowerCutoffs: result.filter(row => row.pairRejectCount > 0).map(row => row.b),
};
const report = { catalogTotals, catalog: result, additionalCanonicalTargets: examples };
console.log(JSON.stringify(report, (_, value) => typeof value === 'bigint' ? value.toString() : value, 2));
