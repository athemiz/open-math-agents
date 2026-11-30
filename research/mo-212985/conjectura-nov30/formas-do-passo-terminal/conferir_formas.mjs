import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

function load(relativePath) {
  return JSON.parse(readFileSync(new URL(relativePath, import.meta.url), 'utf8'),
    (_, value, context) => typeof value === 'number' ? BigInt(context.source) : value);
}

function mod(value, prime) {
  return (value % prime + prime) % prime;
}

function nonresidue(value, prime) {
  let power = mod(value, prime);
  let residue = 1n;
  for (let exponent = (prime - 1n) / 2n; exponent; exponent /= 2n) {
    if (exponent % 2n) residue = residue * power % prime;
    power = power * power % prime;
  }
  return residue === prime - 1n;
}

function triangular(index) {
  return index * (index + 1n) / 2n;
}

const lower = load('../../conjectura-nov29/niveis-do-deficit/catalogo/catalog.json').rows;
const upper = load('../../upper-level-audit/results.json').rows;
const cases = new Map();
for (const row of lower) {
  const { B, t, p, E } = row;
  const W = BigInt(row.preceding_prime_sum);
  const U = BigInt(row.P_B);
  assert.equal(triangular(B) - U, triangular(t));
  assert.equal(W + p, BigInt(row.P_p));
  assert.equal(W + p - triangular(t), E);
  assert(0n <= E && E < p);
  cases.set(`${B}:${p}`, { B, t, p, E, W, U, anchor: 'lower' });
}
for (const row of upper) {
  const { p, t, canonical_lower_cutoff: B, lower_excess_at_endpoint: E } = row;
  const W = BigInt(row.jump[0]);
  const U = triangular(B) - triangular(t) - E;
  assert.equal(W + p, BigInt(row.jump[1]));
  assert.equal(W + p, triangular(t));
  assert(0n <= E && E < B && E < p);
  if (!cases.has(`${B}:${p}`)) cases.set(`${B}:${p}`, { B, t, p, E, W, U, anchor: 'upper' });
}

let falseCrossings = 0;
let bothLocalTestsPass = 0;
let maxWeight = 0n;
let maxLocalWeight = 0n;
for (const { B, t, p, E, W, U, anchor } of cases.values()) {
  const x = 2n * t + 1n;
  const y = 2n * B + 1n;
  const A1 = 8n * W + 1n;
  const A2 = A1 + 8n * U;
  const minus = (A1 + A2 - (y - x)**2n) / 2n;
  const plus = ((y + x)**2n - A1 - A2) / 2n;
  const determinant = cross => cross**2n - A1 * A2;
  const value = (cross, a, b) => A1 * a**2n + 2n * cross * a * b + A2 * b**2n;

  if (anchor === 'lower') {
    assert.equal(determinant(minus), 8n * (p - E) * (y - x)**2n);
    assert.equal(determinant(plus), 8n * (p - E) * (y + x)**2n);
  } else {
    assert.equal(determinant(minus), 8n * p * (y - x)**2n + 16n * E * (E - x * (B - t)));
    assert.equal(determinant(plus), 8n * p * (y + x)**2n + 16n * E * (E + x * (B + t + 1n)));
  }

  if (E === 0n) {
    assert.equal(B, 9n);
    assert.equal(p, 11n);
    for (let a = 0n; a < p; ++a) {
      for (let b = 0n; b < p; ++b) {
        const target = (x * a + y * b)**2n;
        assert.equal(mod(value(minus, a, b), p), mod(target, p));
        assert.equal(mod(value(plus, a, b), p), mod(target, p));
      }
    }
    continue;
  }

  const axesPass = mod(A1, p) !== 0n && mod(A2, p) !== 0n &&
    !nonresidue(A1, p) && !nonresidue(A2, p);
  let witness = nonresidue(A1, p) ? { a: 1n, b: 0n, cross: minus } : undefined;
  if (!witness) {
    for (let a = 0n; a <= 2n && !witness; ++a) {
      for (const cross of [minus, plus]) {
        for (const signedWeight of a === 0n ? [0n] : [a, -a]) {
          if (nonresidue(value(cross, signedWeight, 1n), p)) witness ??= { a: signedWeight, b: 1n, cross };
        }
      }
    }
  }
  assert(witness, `no witness at B=${B}, p=${p}`);
  const weight = witness.a < 0n ? -witness.a : witness.a;
  if (weight > maxWeight) maxWeight = weight;
  ++falseCrossings;
  if (axesPass) {
    ++bothLocalTestsPass;
    if (weight > maxLocalWeight) maxLocalWeight = weight;
    console.log(`B=${B}, p=${p}, ${anchor}, Q${witness.cross === minus ? '-' : '+'}` +
      `(${witness.a},${witness.b}) ≡ ${mod(value(witness.cross, witness.a, witness.b), p)} (mod p)`);
  }
}
assert.equal(cases.size, 29);
assert.equal(falseCrossings, 28);
assert.equal(bothLocalTestsPass, 9);
console.log(`${falseCrossings} falsos cortes |a| ≤ ${maxWeight}`);
console.log(`${bothLocalTestsPass} com as coordenadas quadráticas não nulas, |a| ≤ ${maxLocalWeight}`);
