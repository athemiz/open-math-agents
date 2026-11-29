"use strict";

const sieveLimit = 200000;
const numeratorLimit = 4;
const localRadius = 32;
const jitter = 5;
const smallestFactor = new Uint32Array(sieveLimit + 1);
for (let p = 2; p * p <= sieveLimit; p++) {
  if (smallestFactor[p]) continue;
  for (let n = p * p; n <= sieveLimit; n += p) {
    if (!smallestFactor[n]) smallestFactor[n] = p;
  }
}

const isPrime = x => x >= 2 && !smallestFactor[x];
const triangular = x => x * (x + 1) / 2;
function floorQuotient(numerator, denominator) {
  const remainder = numerator % denominator;
  return (numerator - remainder) / denominator - Number(remainder < 0);
}
const sums = new Float64Array(sieveLimit + 1);
const counts = new Uint32Array(sieveLimit + 1);
for (let x = 1; x <= sieveLimit; x++) {
  sums[x] = sums[x - 1] + (isPrime(x) ? x : 0);
  counts[x] = counts[x - 1] + Number(isPrime(x));
}
const complement = x => triangular(x) - sums[x];

function leastNonprimeCut(value, upper) {
  let lower = 1;
  while (lower < upper) {
    const middle = Math.floor((lower + upper) / 2);
    if (complement(middle) >= value) upper = middle;
    else lower = middle + 1;
  }
  return lower;
}

function eligibleFactors(x) {
  const factors = [];
  let remainder = x;
  while (remainder > 1 && factors.length <= 3) {
    const q = smallestFactor[remainder] || remainder;
    if (q === factors.at(-1)) return null;
    factors.push(q);
    remainder /= q;
  }
  return remainder === 1 && factors.length === 3 && factors[0] ** 4 > x ? factors : null;
}

function findSwap(lo, hi, shift) {
  for (let deleted = Math.max(lo, lo - shift); deleted <= Math.min(hi, hi - shift); deleted++) {
    if (!isPrime(deleted)) continue;
    const inserted = deleted + shift;
    const factors = eligibleFactors(inserted);
    if (factors) return { deleted, inserted, factors };
  }
  return null;
}

function around(x, radius, shift) {
  const left = findSwap(x - radius, x - localRadius - 1, shift);
  if (!left) return null;
  const right = findSwap(x + localRadius + 1, x + radius, -shift);
  return right ? [left, right] : null;
}

function findExample() {
  for (let p = 100003; p < 170000; p += 2) {
    if (!isPrime(p)) continue;
    let t = Math.floor((Math.sqrt(8 * sums[p] + 1) - 1) / 2) + 1;
    while (triangular(t) % 2 !== sums[p] % 2) t++;
    const target = triangular(t);
    let B = leastNonprimeCut(target, p);
    while (isPrime(B) || complement(B) % 2 !== target % 2) B++;
    const deltaB = complement(B) - target;
    if (deltaB <= 0 || !(t < B && B < p)) continue;

    let gap = Math.min(B - t, B / (numeratorLimit + 1));
    for (let a = 1; a <= numeratorLimit; a++) {
      const nearest = Math.floor(a * p / B);
      for (const b of [Math.max(a + 1, nearest), Math.max(a + 1, nearest + 1)]) {
        gap = Math.min(gap, Math.abs(p * a / b - B));
      }
    }
    const lowerRadius = Math.floor(gap / 3);
    const upperRadius = Math.floor(Math.min(p / (numeratorLimit + 1), p - B, sieveLimit - p) / 3);
    if (lowerRadius < deltaB + localRadius || upperRadius < target - sums[p] + localRadius) continue;
    const lowerSwaps = around(B, lowerRadius, deltaB);
    if (!lowerSwaps) continue;
    const upperSwaps = around(p, upperRadius, target - sums[p]);
    if (!upperSwaps) continue;
    return { p, t, B, target, lowerRadius, upperRadius, lowerSwaps, upperSwaps };
  }
  throw new Error("No finite control found.");
}

function validate(example) {
  const { p, t, B, target, lowerSwaps, upperSwaps } = example;
  const edited = new Map();
  for (const { deleted, inserted } of [...lowerSwaps, ...upperSwaps]) {
    if (edited.has(deleted) || edited.has(inserted) || deleted <= t || inserted <= t) {
      throw new Error("Edits must be distinct and strictly above t.");
    }
    edited.set(deleted, -1);
    edited.set(inserted, 1);
  }
  const modified = new Float64Array(sieveLimit + 1);
  const modifiedCounts = new Uint32Array(sieveLimit + 1);
  for (let x = 1; x <= sieveLimit; x++) {
    const membership = Number(isPrime(x)) + (edited.get(x) ?? 0);
    if (membership < 0 || membership > 1) throw new Error("Invalid membership.");
    modified[x] = modified[x - 1] + x * membership;
    modifiedCounts[x] = modifiedCounts[x - 1] + membership;
  }
  if (modified[p] !== target || triangular(B) - modified[B] !== target ||
      !(sums[p] < target && target < complement(B)) ||
      modifiedCounts[B] !== counts[B] || modifiedCounts[p] !== counts[p]) {
    throw new Error("Incorrect central prefixes.");
  }

  const probesChecked = new Uint8Array(sieveLimit + 1);
  function examine(index) {
    for (let q = Math.max(0, index - jitter); q <= index + jitter; q++) {
      if (probesChecked[q]) continue;
      if (modified[q] !== sums[q] || modifiedCounts[q] !== counts[q]) {
        throw new Error(`Modified quotient prefix at ${q}.`);
      }
      probesChecked[q] = 1;
    }
  }

  for (const x of [t, B, p]) {
    for (let q = x - localRadius; q <= x + localRadius; q++) {
      if (edited.has(q)) throw new Error(`Modified local primality at ${q}.`);
    }
    for (let a = 1; a <= numeratorLimit; a++) {
      // Larger denominators always give (0, 1) and (-1, 0), respectively.
      const beyond = (2 * x + 1) * a + 1;
      for (let b = a + 1; b <= beyond; b++) {
        const plain = x * a;
        const centered = (2 * x + 1) * a - b;
        examine(floorQuotient(plain, b));
        examine(-floorQuotient(-plain, b));
        examine(floorQuotient(centered, 2 * b));
        examine(-floorQuotient(-centered, 2 * b));
      }
    }
  }
  return probesChecked.reduce((total, hit) => total + hit, 0);
}

const example = findExample();
console.log(JSON.stringify({
  numeratorLimit,
  jitter,
  localRadius,
  ...example,
  genuinePrime: sums[example.p],
  genuineComplement: complement(example.B),
  distinctQuotientProbes: validate(example),
}, null, 2));
