"use strict";

const bound = Number(process.argv[2] ?? 2 ** 23);
if (!Number.isSafeInteger(bound) || bound < 128 || bound > 2 ** 24 || !Number.isInteger(Math.log2(bound))) {
  throw new Error("Use a power of two between 2^7 and 2^24.");
}

const composite = new Uint8Array(bound + 1);
for (let p = 2; p * p <= bound; p++) {
  if (composite[p]) continue;
  for (let n = p * p; n <= bound; n += p) composite[n] = 1;
}

function checkPhaseDifference(previous, p, sum, rank) {
  const q = BigInt(p);
  const r = BigInt(previous);
  const mass = BigInt(sum);
  const a = BigInt(rank);
  const numerator = (a * q - mass) * r - ((a - 1n) * r - (mass - q)) * q;
  if (numerator !== (mass - q) * (q - r)) throw new Error(`Phase identity failed at ${p}`);
}

function summarize(first, second, residues, terminalDivisors, exact) {
  const cosines = new Float64Array(17);
  const sines = new Float64Array(17);
  for (const residue of residues) {
    for (let k = 1; k <= 16; k++) {
      const phase = 2 * Math.PI * k * residue;
      cosines[k] += Math.cos(phase);
      sines[k] += Math.sin(phase);
    }
  }

  residues.sort((x, y) => x - y);
  const count = residues.length;
  let high = 0;
  let low = 0;
  for (let i = 0; i < count; i++) {
    high = Math.max(high, (i + 1) / count - residues[i]);
    low = Math.max(low, residues[i] - i / count);
  }
  const maxWeyl = Math.max(...cosines.map((real, k) => Math.hypot(real, sines[k]) / count));
  return {
    octave: [first, second],
    primes: count,
    intervalDiscrepancy: Number((high + low).toPrecision(8)),
    maxWeyl16: Number(maxWeyl.toPrecision(8)),
    terminalDivisors,
    exact,
  };
}

const octaves = [];
let lower = 2;
let upper = 4;
let sum = 2;
let rank = 1;
let previous = 2;
let residues = [];
let terminalDivisors = [];
let exact = [];
let center = 0;
let complement = 0;
for (let p = 3; p <= bound; p++) {
  if (p > upper) {
    octaves.push(summarize(lower, upper, residues, terminalDivisors, exact));
    lower = upper;
    upper *= 2;
    residues = [];
    terminalDivisors = [];
    exact = [];
  }
  if (composite[p]) continue;
  sum += p;
  rank++;
  checkPhaseDifference(previous, p, sum, rank);
  previous = p;
  const remainder = sum % p;
  residues.push(remainder / p);
  if (remainder === 0) terminalDivisors.push(p);

  while (center < bound && complement < sum) {
    center++;
    if (center === 1 || composite[center]) complement += center;
  }
  const squareRoot = Math.round(Math.sqrt(8 * sum + 1));
  if (squareRoot ** 2 !== 8 * sum + 1) continue;

  const index = (squareRoot - 1) / 2;
  if (complement === sum) exact.push({ p, t: index, B: center, value: sum });
  const a = BigInt(2 * p + 1);
  const b = BigInt(2 * index + 1);
  const mass = BigInt(sum);
  const prime = BigInt(p);
  if (4n * a * a * mass * (a - 1n) !== prime * (b * b * (a + 1n) * (a - 1n) + b * b - a * a)) {
    throw new Error(`Rational-approximation identity failed at ${p}`);
  }
}
octaves.push(summarize(lower, upper, residues, terminalDivisors, exact));
console.log(JSON.stringify({ bound, octaves }, null, 2));
