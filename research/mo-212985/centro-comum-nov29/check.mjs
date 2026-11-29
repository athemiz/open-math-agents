import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';

const scale = 10n ** 150n;
const terms = 160n;
const maximumNumerator = 10n ** 30n + 1n;

function ceiling(numerator, denominator) {
  return (numerator + denominator - 1n) / denominator;
}

function atanhLog(numerator, denominator) {
  assert(denominator <= numerator && numerator <= 2n * denominator);
  const difference = numerator - denominator;
  const sum = numerator + denominator;
  let power = scale * difference / sum;
  let lower = 0n;
  for (let index = 0n; index < terms; index++) {
    lower += 2n * power / (2n * index + 1n);
    power = power * difference * difference / (sum * sum);
  }
  const tail = ceiling(9n * scale, 4n * (2n * terms + 1n) * 3n ** (2n * terms + 1n));
  return [lower, lower + 4n * terms + tail];
}

const logTwo = atanhLog(2n, 1n);

function logBounds(numerator, denominator = 1n) {
  assert(numerator >= denominator && denominator > 0n);
  let exponent = 0n;
  while (2n * denominator <= numerator) {
    denominator *= 2n;
    exponent++;
  }
  const mantissa = atanhLog(numerator, denominator);
  return [exponent * logTwo[0] + mantissa[0], exponent * logTwo[1] + mantissa[1]];
}

function gapBounds(z) {
  const [logLower, logUpper] = logBounds(z);
  const correctionDenominator = 16n * z * z;
  const lower = logLower - ceiling(7n * scale, correctionDenominator);
  const upper = logUpper - 7n * scale / correctionDenominator;
  const widthDenominator = z ** 4n;
  const widthLower = 10n * logLower / widthDenominator;
  const widthUpper = ceiling(10n * logUpper, widthDenominator);
  return {
    left: [lower - widthUpper, upper - widthLower],
    right: [lower + widthLower, upper + widthUpper],
  };
}

function lineMeetsFirstOddNumerator(level) {
  const lastIndex = (maximumNumerator - 7n) / 2n;
  let lower = 0n;
  let upper = lastIndex + 1n;
  while (lower < upper) {
    const index = (lower + upper) / 2n;
    const numerator = 7n + 2n * index;
    const { right } = gapBounds(numerator);
    if (right[1] < level) {
      lower = index + 1n;
    } else {
      assert(right[0] >= level, `unresolved right boundary at ${numerator}`);
      upper = index;
    }
  }
  if (lower > lastIndex) return false;
  const numerator = 7n + 2n * lower;
  const { left } = gapBounds(numerator);
  assert(left[0] > level || left[1] <= level, `unresolved left boundary at ${numerator}`);
  return left[1] <= level;
}

let levels = 0;
const firstLevel = gapBounds(7n).left[0] * 2n / scale;
const lastLevel = ceiling(gapBounds(maximumNumerator).right[1] * 2n, scale);
for (let level = firstLevel; level <= lastLevel; level++) {
  assert(!lineMeetsFirstOddNumerator(level * scale / 2n), `surviving level ${level}`);
  levels++;
}

function gcd(first, second) {
  while (second !== 0n) [first, second] = [second, first % second];
  return first;
}

function isPrime(candidate) {
  if (candidate < 2n || candidate % 2n === 0n) return candidate === 2n;
  for (let factor = 3n; factor * factor <= candidate; factor += 2n) {
    if (candidate % factor === 0n) return false;
  }
  return true;
}

function triangular(index) {
  return index * (index + 1n) / 2n;
}

function upperMassRatioFits(t, p) {
  const [lowerLog, upperLog] = logBounds(p);
  const lowerAxlerEdge = upperLog - scale / 2n - scale ** 2n / (4n * upperLog)
    - 2n * scale ** 3n / upperLog ** 2n;
  const upperAxlerEdge = lowerLog - scale / 2n - ceiling(scale ** 2n, 4n * lowerLog)
    + scale ** 3n / upperLog ** 2n;
  const requiredNumerator = scale * triangular(p);
  const requiredDenominator = triangular(t);
  return lowerAxlerEdge * requiredDenominator < requiredNumerator
    && requiredNumerator < upperAxlerEdge * requiredDenominator;
}

function comparison(t, B, p) {
  const a = 2n * t + 1n;
  const c = 2n * B + 1n;
  const w = 2n * p + 1n;
  const lowerGcd = gcd(a, c);
  const upperGcd = gcd(a, w);
  const k = (B - t) / lowerGcd;
  const x = a / lowerGcd;
  const y = a / upperGcd;
  const z = w / upperGcd;
  const Rnumerator = z * z;
  const Rdenominator = y * y;
  const [logLower, logUpper] = logBounds(z, y);
  const rLower = scale * Rnumerator / Rdenominator;
  const rUpper = ceiling(scale * Rnumerator, Rdenominator);
  const correctionLower = 7n * scale * Rdenominator / (16n * Rnumerator);
  const correctionUpper = ceiling(7n * scale * Rdenominator, 16n * Rnumerator);
  const estimate = [
    rLower - logUpper - 3n * scale / 4n + correctionLower,
    rUpper - logLower - 3n * scale / 4n + correctionUpper,
  ];
  const lowerF = scale * x / (4n * k);
  const upperF = ceiling(scale * x, 4n * k);
  const toleranceLower = 10n * logLower * Rdenominator ** 2n / Rnumerator ** 2n;
  const toleranceUpper = ceiling(10n * logUpper * Rdenominator ** 2n, Rnumerator ** 2n);
  const difference = [lowerF - estimate[1], upperF - estimate[0]];
  const isInRange = Rnumerator > 28n * Rdenominator;
  return {
    k, x, y, z, lowerGcd, upperGcd, isInRange,
    inside: difference[0] > -toleranceLower && difference[1] < toleranceLower,
    reject: difference[0] > toleranceUpper || difference[1] < -toleranceUpper,
    diagnostic: {
      difference: Number(difference[0]) / Number(scale),
      tolerance: Number(toleranceUpper) / Number(scale),
    },
  };
}

const known = comparison(7n, 9n, 11n);
assert(!known.isInRange && known.k === 2n && known.y === 15n);
assert(triangular(7n) === 28n && triangular(9n) - 17n === 28n && 2n + 3n + 5n + 7n + 11n === 28n);

const controls = [
  {
    label: 'known exact lower coincidence and first upper crossing',
    t: 18804014192964n, B: 19124668901030n, p: 106016100865679n,
    lowerPrimeSum: 6081005402416398181331835n,
    upperPrimeSum: 176795474884643945101511606n,
  },
  {
    label: 'excluded arithmetic direction with a genuine prime p and even B',
    t: 116577069561187n, B: 118442302674166n, p: 676147003454887n,
    lowerPrimeSum: 219901947875475874232976791n,
    upperPrimeSum: 6795153526960305598043447990n,
  },
];

const verified = controls.map(({ label, t, B, p, lowerPrimeSum, upperPrimeSum }, index) => {
  assert(isPrime(p));
  const target = triangular(t);
  const lowerResidual = triangular(B) - lowerPrimeSum - target;
  const upperResidual = upperPrimeSum - target;
  const geometry = comparison(t, B, p);
  const requiredUpperMassRatioFits = upperMassRatioFits(t, p);
  assert(geometry.isInRange);
  if (index === 0) {
    assert(lowerResidual === 0n && 0n < upperResidual && upperResidual < p);
    assert(geometry.inside && !geometry.reject);
  } else {
    assert(B % 2n === 0n && geometry.k === 1n && geometry.y === 5n && geometry.z === 29n);
    assert(geometry.reject && lowerResidual !== 0n && upperResidual !== 0n);
    assert(requiredUpperMassRatioFits);
  }
  if (process.argv[2]) {
    const execute = value => BigInt(execFileSync(process.argv[2], [String(value), '--deleglise_rivat', '--threads=1'], { encoding: 'utf8' }).trim());
    assert.equal(execute(B), lowerPrimeSum);
    assert.equal(execute(p), upperPrimeSum);
  }
  return { label, t, B, p, target, lowerResidual, upperResidual, requiredUpperMassRatioFits, geometry };
});

console.log(JSON.stringify({
  finite: { k: 1, y: 1, minimumNumerator: 7, maximumNumerator, levels, survivors: 0 },
  known: { t: 7, B: 9, p: 11, value: 28, geometry: known },
  primeSumsRecomputedWithDelegliseRivat: Boolean(process.argv[2]),
  verified,
}, (_, value) => typeof value === 'bigint' ? value.toString() : value, 2));
