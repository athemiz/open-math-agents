"use strict";

const assert = require("node:assert/strict");
const { readFileSync } = require("node:fs");
const path = require("node:path");

function primesThrough(limit) {
  const composite = new Uint8Array(limit + 1);
  const primes = [];
  for (let p = 2; p <= limit; p += 1) {
    if (composite[p]) continue;
    primes.push(p);
    for (let multiple = p * p; multiple <= limit; multiple += p) composite[multiple] = 1;
  }
  return primes;
}

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function mod(value, modulus) {
  const remainder = value % modulus;
  return remainder < 0n ? remainder + modulus : remainder;
}

function firstEvenRepresentative(value, modulus, low) {
  let residue = mod(value, modulus);
  const step = modulus * (2n / gcd(modulus, 2n));
  if (residue % 2n === 1n) {
    if (modulus % 2n === 0n) return null;
    residue += modulus;
  }
  return low + mod(residue - low, step);
}

function triangular(n) {
  return n * (n + 1n) / 2n;
}

function structuralModuli(B, t, Y, U, smallPrimes) {
  const forms = [Y, U, triangular(B), 2n * B + 1n, 2n * t + 1n];
  const product = forms.reduce((a, b) => a * b, 1n);
  const factors = smallPrimes.filter((p) => product % p === 0n);
  const moduli = [1n];
  for (const factor of factors) {
    for (const old of moduli.slice()) moduli.push(factor * old);
  }
  return moduli.sort((a, b) => (a < b ? -1 : a === b ? 0 : 1));
}

function checkArchived(catalogPath) {
  const data = JSON.parse(readFileSync(catalogPath, "utf8"));
  const smallPrimes = primesThrough(2000).map(BigInt);
  return data.records.filter((row) => row.neighbors).map((row) => {
    const B = BigInt(row.B);
    const t = BigInt(row.t);
    const Y = BigInt(row.target);
    const U = BigInt(row.lower_mass);
    assert.equal(Y, triangular(t));
    assert.equal(Y + U, triangular(B));
    const left = row.neighbors.find((entry) => entry.lag === -1);
    const right = row.neighbors.find((entry) => entry.lag === 1);
    assert(left && right && left.q < row.p && row.p < right.q && left.q > 2);
    const leftMass = BigInt(left.prime_mass);
    const rightMass = BigInt(right.prime_mass);
    const low = 2n;
    const high = BigInt(right.q - left.q) - 2n;
    const test = leftMass + rightMass - 2n * Y;
    const witness = structuralModuli(B, t, Y, U, smallPrimes)
      .find((q) => {
        if (q <= 1n) return false;
        const representative = firstEvenRepresentative(test, q, low);
        return representative === null || representative > high;
      });
    return {
      B: row.B,
      t: row.t,
      p: row.p,
      leftPrime: left.q,
      rightPrime: right.q,
      DAtEquality: test.toString(),
      allowedDeterminant: [Number(low), Number(high)],
      modulus: witness?.toString() ?? null,
      leftMassResidue: witness ? mod(leftMass, witness).toString() : null,
      rightMassResidue: witness ? mod(rightMass, witness).toString() : null,
      targetResidue: witness ? mod(Y, witness).toString() : null,
      leastEvenRepresentative: witness ? firstEvenRepresentative(test, witness, low)?.toString() ?? null : null,
    };
  });
}

function checkPrimeWindows() {
  const primes = primesThrough(5000).filter((p) => p > 2).map(BigInt);
  const sums = [];
  let sum = 2n;
  for (const prime of primes) {
    sum += prime;
    sums.push(sum);
  }
  let determinants = 0;
  for (let j = 10; j < primes.length - 10; j += 7) {
    for (let r = 1n; r <= 8n; r += 1n) {
      for (let s = 1n; s <= 8n; s += 1n) {
        const i = j - Number(r);
        const k = j + Number(s);
        const g = gcd(r, s);
        const W = primes[k] - primes[i];
        const D = (r * sums[k] + s * sums[i] - (r + s) * sums[j]) / g;
        assert(D % 2n === 0n);
        assert(D >= r * s / g * (r + s));
        assert(D <= r * s / g * (W - r - s));
        determinants += 1;
      }
    }
  }
  let concentrationBounds = 0;
  for (let i = 0; i + 64 < primes.length; i += 17) {
    const N = 65n;
    const W = primes[i + 64] - primes[i];
    for (const q of [3n, 6n, 13n, 42n, 91n, 2310n, 30030n, 9699690n]) {
      const counts = new Map();
      for (const value of sums.slice(i, i + 65)) {
        const r = mod(value, q);
        counts.set(r, (counts.get(r) ?? 0n) + 1n);
      }
      for (const count of counts.values()) {
        if (count > 2n) assert(2n * q * (count - 2n) ** 3n <= W * (N - 1n) ** 2n);
      }
      concentrationBounds += 1;
    }
  }
  return { determinants, concentrationBounds };
}

const catalogPath = process.argv[2] ?? path.join(
  __dirname, "..", "duas-fatoracoes-reais", "transported_witnesses.json"
);
const rows = checkArchived(catalogPath);
assert.equal(rows.length, 20);
assert.equal(rows.find((row) => row.B === 9).modulus, null);
assert(rows.filter((row) => row.B !== 9).every((row) => row.modulus !== null));
const output = { ...checkPrimeWindows(), rows };
console.log(JSON.stringify(output, null, 2));
