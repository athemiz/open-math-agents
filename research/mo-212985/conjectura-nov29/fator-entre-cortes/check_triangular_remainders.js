const assert = require("node:assert/strict");
const { readFileSync } = require("node:fs");
const { join } = require("node:path");

function recurrence(n, first, second, maxIndex) {
    const terms = [first, second];
    while (terms.length <= maxIndex) {
        terms.push(n * terms.at(-1) - terms.at(-2));
    }
    return terms;
}

function gcd(a, b) {
    while (b !== 0n) [a, b] = [b, a % b];
    return a;
}

function integerSquareRoot(value) {
    let low = 0n;
    let high = 1n;
    while (high * high <= value) high *= 2n;
    while (high - low > 1n) {
        const midpoint = (low + high) / 2n;
        if (midpoint * midpoint <= value) low = midpoint;
        else high = midpoint;
    }
    return low;
}

function triangular(index) {
    return index * (index + 1n) / 2n;
}

function factorial(index) {
    let value = 1n;
    for (let i = 2n; i <= index; i++) value *= i;
    return value;
}

function exponentialPartialSum(u, v, degree) {
    const degreeFactorial = factorial(degree);
    const denominator = degreeFactorial * v ** degree;
    let numerator = 0n;
    let termFactorial = 1n;
    for (let i = 0n; i <= degree; i++) {
        numerator += u ** i * v ** (degree - i) * (degreeFactorial / termFactorial);
        termFactorial *= i + 1n;
    }
    return { numerator, denominator };
}

let identities = 0;
for (let k = 1n; k <= 120n; k++) {
    const n = 4n * k + 2n;
    const delta = k * (k + 1n) - 1n;
    const F = recurrence(n, 0n, 1n, 13);
    const L = recurrence(n, 2n, n, 13);
    const a = recurrence(n, 1n, (k + 1n) * (k + 2n), 27);
    for (let i = 0; i <= 1; i++) {
        const companion = 2n * a[i + 1] - n * a[i];
        assert.equal(companion ** 2n - (n ** 2n - 4n) * a[i] ** 2n, 4n * delta ** 2n);
        for (let r = 0; r <= 12; r++) {
            const low = a[i] * L[r] + (companion - 2n * delta) * F[r];
            const high = a[i] * L[r] + (companion + 2n * delta) * F[r];
            const term = a[i + 2 * r];
            assert(low > 0n);
            assert.equal(low * high, 4n * a[i] * term);
            assert(high ** 2n <= 4n * (n + 2n) * delta * term);
            identities++;
        }
    }
}
assert.equal(identities, 3120);

const a = recurrence(302n, 1n, 5852n, 13);
const h = a[12];
const J = a[13];
const b = (h + J - 1n) / 2n;
const t = (J - h - 1n) / 2n;
const U = h * J / 2n;
const A = 4059825n;
const g = gcd(h, J);
assert.equal(b, 1689431985436999166309233734762238n);
assert.equal(t, 1678280497328958950977208359126425n);
assert.equal(g, 1n);
assert.equal(A, triangular(2849n));
assert.equal(8n * A + 1n, (g * 5699n) ** 2n);
assert.equal(triangular(t), 75n * U + A);
assert(A > 5000n && 2n * A > 75n);
assert(76n * U < triangular(b) && 1000n * triangular(b) < 76001n * U);

const degree = 300n;
const denominator = 1000n;
const lowerInput = 76505n;
const upperInput = 76515n;
const lowerSeries = exponentialPartialSum(lowerInput, denominator, degree);
const upperSeries = exponentialPartialSum(upperInput, denominator, degree);
assert(upperSeries.numerator > b * upperSeries.denominator);

// The successive term ratio in the lower series tail is below one half.
assert(2n * lowerInput < (degree + 2n) * denominator);
const tailDenominatorFactor = (degree + 1n) * denominator;
const upperBoundForLowerExponential = lowerSeries.numerator * tailDenominatorFactor
    + 2n * lowerInput ** (degree + 1n);
assert(upperBoundForLowerExponential < b * lowerSeries.denominator * tailDenominatorFactor);
assert(5699n * 128n * 77n ** 3n < b);
assert(5699n * 40n * 77n < b);

const archivePath = process.argv[2] ?? join(__dirname, "../../cobertura_36t.json");
const archive = JSON.parse(readFileSync(archivePath, "utf8"));
const lowerPairs = archive.all_triangular_nonprime_pairs.filter((row) => row.Endpoint > 1);
const triangularRemainders = lowerPairs.filter((row) => {
    const y = BigInt(row.Sum);
    const u = triangular(BigInt(row.Endpoint)) - y;
    const discriminant = 8n * (y % u) + 1n;
    return integerSquareRoot(discriminant) ** 2n === discriminant;
});
assert.equal(lowerPairs.length, 20);
assert.equal(triangularRemainders.length, 0);

console.log(JSON.stringify({
    factorizationIdentities: identities,
    exampleVerifiedWithExactIntegers: true,
    archivedLowerPairs: lowerPairs.length,
    archivedPairsWithTriangularRemainder: triangularRemainders.length,
}, null, 2));
