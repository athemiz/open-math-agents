"use strict";

const assert = require("node:assert/strict");
const { readFileSync } = require("node:fs");
const path = require("node:path");

function trace(degree, base, modulus = null) {
  if (degree === 0) return 1n;
  let previous = 1n;
  let current = base;
  for (let index = 1; index < degree; index += 1) {
    let next = 2n * base * current - previous;
    if (modulus !== null) next = ((next % modulus) + modulus) % modulus;
    [previous, current] = [current, next];
  }
  return current;
}

function secondKind(degree, base) {
  let previous = 0n;
  let current = 1n;
  for (let index = 0; index < degree; index += 1) {
    [previous, current] = [current, 2n * base * current - previous];
  }
  return current;
}

function triangular(index) {
  return index * (index + 1n) / 2n;
}

function mass(center) {
  assert.equal(center % 2n, 1n);
  return triangular((center - 1n) / 2n);
}

function gcd(left, right) {
  while (right !== 0) [left, right] = [right, left % right];
  return left;
}

function valuation(value, prime) {
  assert(value > 0n);
  let exponent = 0;
  while (value % prime === 0n) {
    value /= prime;
    exponent += 1;
  }
  return exponent;
}

function pellExponent(center) {
  assert(center >= 3n && center % 2n === 1n);
  let exponent = 1;
  for (let degree = 2; trace(degree, 3n) <= center; degree += 1) {
    let low = 1n;
    let high = (center - 1n) / 2n;
    while (low <= high) {
      const mid = (low + high) / 2n;
      const value = trace(degree, 2n * mid + 1n);
      if (value === center) {
        exponent = degree;
        break;
      }
      if (value < center) low = mid + 1n;
      else high = mid - 1n;
    }
  }
  return exponent;
}

function checkFactorizations() {
  let pairs = 0;
  for (let degree = 2; degree <= 15; degree += 1) {
    for (let a = 5n; a <= 25n; a += 2n) {
      const A = trace(degree, a);
      const q = secondKind(degree - 1, a);
      assert.equal(mass(A), mass(a) * q ** 2n);
      if (degree % 2 === 1) {
        const k = (degree - 1) / 2;
        const left = secondKind(k, a);
        const right = secondKind(k - 1, a);
        assert.equal(A - 1n, (a - 1n) * (left + right) ** 2n);
        assert.equal(A + 1n, (a + 1n) * (left - right) ** 2n);
      }
      for (let b = 3n; b < a; b += 2n) {
        const B = trace(degree, b);
        const lower = mass(A) - mass(B);
        const baseDifference = mass(a) - mass(b);
        const evenExponent = valuation(BigInt(degree), 2n);
        assert.equal(valuation(lower, 2n), valuation(baseDifference, 2n) + 2 * evenExponent);
        assert.equal(valuation(mass(A), 2n), valuation(mass(a), 2n) + 2 * evenExponent);
        assert.equal(valuation(mass(B), 2n), valuation(mass(b), 2n) + 2 * evenExponent);
        if (degree % 2 === 1) {
          assert.equal((A - B) % (a - b), 0n);
          assert.equal((A + B) % (a + b), 0n);
          const minusQuotient = (A - B) / (a - b);
          const plusQuotient = (A + B) / (a + b);
          assert(minusQuotient > 1n && plusQuotient > 1n && baseDifference > 1n);
          assert.equal(lower, baseDifference * minusQuotient * plusQuotient);
        } else {
          const halfA = trace(degree / 2, a);
          const halfB = trace(degree / 2, b);
          assert.equal(lower, 4n * (mass(halfA) - mass(halfB)) * (halfA ** 2n + halfB ** 2n - 1n));
        }
        for (const prime of [3n, 5n, 7n, 11n, 13n]) {
          const exponent = valuation(BigInt(degree), prime);
          if (exponent === 0) continue;
          if (lower % prime === 0n) assert(valuation(lower, prime) >= 1 + exponent);
          for (const value of [mass(A), mass(B)]) {
            if (value % prime === 0n) assert(valuation(value, prime) >= 1 + 2 * exponent);
          }
          if (lower % prime === 0n && mass(B) % prime === 0n) {
            assert(valuation(lower, prime) >= 1 + 2 * exponent);
          }
        }
        pairs += 1;
      }
    }
  }
  return pairs;
}

function checkLifts() {
  let congruences = 0;
  for (const prime of [3n, 5n, 7n, 11n, 13n]) {
    const p = Number(prime);
    for (let exponent = 1; exponent <= 3; exponent += 1) {
      const power = p ** exponent;
      const modulus = prime ** BigInt(exponent + 1);
      for (let base = 0n; base < prime ** 2n; base += 1n) {
        const value = trace(power, base, modulus);
        assert.equal(value, trace(power, base % prime, modulus));
        assert.equal(value % prime, base % prime);
        const preimage = trace(2, base, modulus);
        const observed = trace(2 * power, base, modulus);
        assert.equal(observed, trace(power, preimage % prime, modulus));
        congruences += 1;
      }
    }
  }
  return congruences;
}

function checkCatalog(catalogPath) {
  const data = JSON.parse(readFileSync(catalogPath, "utf8"));
  assert.equal(data.all_triangular_nonprime_pairs.length, 21);
  return data.all_triangular_nonprime_pairs.map((row) => {
    assert(Number.isSafeInteger(row.Endpoint) && Number.isSafeInteger(row.Index));
    const cutoff = BigInt(row.Endpoint);
    const index = BigInt(row.Index);
    const target = BigInt(row.Sum);
    assert.equal(triangular(index), target);
    const lowerPrimeMass = triangular(cutoff) - target;
    const lowerExponent = pellExponent(2n * cutoff + 1n);
    const targetExponent = pellExponent(2n * index + 1n);
    const commonExponent = gcd(lowerExponent, targetExponent);
    const upperPrimeMass = row.Above === undefined ? null : target + BigInt(row.Above);
    return {
      cutoff: row.Endpoint,
      index: row.Index,
      lowerPrimeMass: lowerPrimeMass.toString(),
      upperPrimeMass: upperPrimeMass === null ? null : upperPrimeMass.toString(),
      exactUpperHit: row.Above === 0 && Number.isSafeInteger(row.UpperPrime),
      lowerExponent,
      targetExponent,
      commonExponent,
    };
  });
}

const catalogPath = process.argv[2] ?? path.join(__dirname, "..", "..", "cobertura_36t.json");
const output = {
  factorizationPairs: checkFactorizations(),
  liftCongruences: checkLifts(),
  genuineLowerHits: checkCatalog(catalogPath),
};
console.log(JSON.stringify(output, null, 2));
