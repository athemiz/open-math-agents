import assert from 'node:assert/strict';

const primeSumNumerators = [0n, 4n, 2n, 2n, 3n];
const commonDenominator = 2n * 12n * 4n ** 4n;
const logCoefficients = Array(5).fill(0n);
let power = [1n, 0n, 0n, 0n, 0n];

for (let exponent = 1; exponent <= 4; exponent++) {
  const product = Array(5).fill(0n);
  for (let i = 0; i <= 4; i++) {
    for (let j = 1; i + j <= 4; j++) {
      product[i + j] += power[i] * primeSumNumerators[j];
    }
  }
  power = product;
  const factor = commonDenominator / (2n * BigInt(exponent) * 4n ** BigInt(exponent));
  for (let degree = 1; degree <= 4; degree++) {
    logCoefficients[degree] += factor * power[degree];
  }
}

const logNumerators48 = logCoefficients.slice(1).map(value => 48n * value / commonDenominator);
assert.deepEqual(logNumerators48, [24n, 24n, 32n, 51n]);
assert.deepEqual(logCoefficients.slice(1).map(value => 48n * value % commonDenominator), [0n, 0n, 0n, 0n]);

const binomial = [[1n], [1n, 1n], [1n, 2n, 1n], [1n, 3n, 3n, 1n]];
for (const u of [-4n, -1n, 0n, 2n, 5n]) {
  const shifted = binomial.map(row => row.reduce((sum, entry, k) => (
    sum + logNumerators48[k] * entry * (u - 1n) ** BigInt(row.length - k - 1)
  ), 0n));
  assert.deepEqual(shifted, [24n, 24n * u, 24n * u * u + 8n, 24n * u ** 3n + 24n * u + 3n]);
  assert.equal(shifted[3] - 3n * u * shifted[2] + 48n * u ** 3n, 3n);
}

function determinant(matrix) {
  if (matrix.length === 1) return matrix[0][0];
  return matrix[0].reduce((sum, entry, column) => {
    const minor = matrix.slice(1).map(row => row.filter((_, index) => index !== column));
    const multiplier = column % 2 === 0 ? entry : -entry;
    return sum + multiplier * determinant(minor);
  }, 0n);
}

const rows = [[1n, 4n], [2n, 7n], [3n, 6n], [7n, 9n], [8n, 15n], [20n, 17n]];
const quadraticRows = pairs => pairs.map(([n, m]) => [1n, n, m, n * n, n * m, m * m]);
const original = determinant(quadraticRows(rows));
assert.notEqual(original, 0n);
assert.equal(determinant(quadraticRows(rows.map(([n, m]) => [n, 9n * n - m - 12n]))), original);

const radii = [1n, 3n, 4n, 10n, 24n, 222n];
const model = radii.map(r => [1n, r, r ** 2n, r ** 3n, r ** 4n, r ** 5n]);
const vandermonde = radii.reduce((product, r, j) => (
  radii.slice(0, j).reduce((updated, earlier) => updated * (r - earlier), product)
), 1n);
assert.equal(determinant(model), vandermonde);
console.log('Checked prime-sum drift, affine cancellation and exact determinants.');
