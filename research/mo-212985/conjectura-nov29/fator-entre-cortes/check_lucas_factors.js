const assert = require("node:assert/strict");
const { readFileSync } = require("node:fs");
const { join } = require("node:path");

function gcd(a, b) {
    while (b !== 0n) [a, b] = [b, a % b];
    return a;
}

function triangular(n) {
    return n * (n + 1n) / 2n;
}

function primePowers(value) {
    assert(value >= 1n);
    const powers = new Map();
    for (let q = 2n; q * q <= value; q += q === 2n ? 1n : 2n) {
        let power = 1n;
        while (value % q === 0n) {
            power *= q;
            value /= q;
        }
        if (power > 1n) powers.set(q, power);
    }
    if (value > 1n) powers.set(value, value);
    return powers;
}

function joinPrimePowers(...lists) {
    const combined = new Map();
    for (const list of lists) {
        for (const [q, power] of list) {
            combined.set(q, (combined.get(q) ?? 1n) * power);
        }
    }
    return combined;
}

function lucasSequence(n, first, maxIndex) {
    const sequence = [first[0], first[1]];
    for (let j = 2; j <= maxIndex; j++) {
        sequence.push(n * sequence[j - 1] - sequence[j - 2]);
    }
    return sequence;
}

function balancedFactors(n, F, L, j) {
    const r = Math.floor(j / 2);
    if (j % 2 === 1) {
        const low = F[r + 1] - F[r];
        const high = F[r + 1] + F[r];
        assert.equal(low * high, F[j]);
        assert(low % 2n === 1n && high % 2n === 1n);
        assert.equal(gcd(low, high), 1n);
        assert((n - 2n) * high ** 2n <= n * F[j]);
        return [low, high];
    }

    const low = F[r];
    const high = L[r] / 2n;
    assert.equal(L[r] % 4n, 2n);
    assert.equal(L[r] ** 2n - (n ** 2n - 4n) * F[r] ** 2n, 4n);
    assert.equal(2n * low * high, F[j]);
    assert.equal(gcd(low, high), 1n);
    assert(4n * low ** 2n <= n * F[j]);
    assert(4n * high ** 2n <= n * F[j]);
    return [low, high];
}

let models = 0;
let sharedPrimeFactors = 0;
let refinedModels = 0;
for (const n of [6n, 10n, 14n, 18n, 22n, 26n, 30n, 122n, 126n, 202n]) {
    const maxIndex = n <= 30n ? 14 : 8;
    const F = lucasSequence(n, [0n, 1n], maxIndex);
    const L = lucasSequence(n, [2n, n], maxIndex);
    const k = (n - 2n) / 4n;
    for (let j = 2; j <= maxIndex; j++) {
        const J = F[j];
        const M = F[j - 1] * J / 2n;
        assert.equal(gcd(J, F[j - 1]), 1n);
        assert.equal(J ** 2n + F[j - 1] ** 2n - n * J * F[j - 1], 1n);
        const factors = [...balancedFactors(n, F, L, j), ...balancedFactors(n, F, L, j - 1)];
        assert.equal(factors.reduce((a, b) => a * b, 1n), M);
        const powers = joinPrimePowers(...factors.map(primePowers));
        for (const power of powers.values()) {
            assert(4n * power ** 2n <= n * J);
            if (j % 2 === 1) assert((n - 2n) * power ** 2n <= n * J);
        }

        for (const multiplier of [k, k - 1n]) {
            if (multiplier <= 0n) continue;
            const combined = joinPrimePowers(powers, primePowers(multiplier));
            assert.equal([...combined.values()].reduce((a, b) => a * b, 1n), multiplier * M);
            for (const [q, power] of combined) {
                assert(4n * power ** 2n <= multiplier ** 2n * n * J);
                if (powers.has(q) && multiplier % q === 0n) sharedPrimeFactors++;
            }
        }

        if (j % 2 === 0 && (j & (j - 1)) !== 0) {
            let a = 1;
            while (j / 2 % (2 * a) === 0) a *= 2;
            assert.equal(L[j / 2] % L[a], 0n);
            assert(L[a] >= n && L[j / 2] >= n * L[a]);
            for (const q of powers.keys()) {
                assert((n - 1n) * (n - 2n) * q ** 2n <= n * J);
            }
            refinedModels++;
        }
        models++;
    }
}

assert(sharedPrimeFactors > 0);
function factorial(n) {
    let value = 1n;
    for (let i = 2n; i <= n; i++) value *= i;
    return value;
}

assert(31n ** 7n > 8n * factorial(12n));
assert(31n ** 29n > (64n * factorial(21n)) ** 2n);
assert(40n ** 34n > 8n * 199n ** 3n * 40n ** 5n * factorial(34n));

const smallPrimes = [2n, 3n, 5n, 7n, 11n];
const U = smallPrimes.filter((q) => q <= 9n).reduce((a, b) => a + b, 0n);
const Y = smallPrimes.reduce((a, b) => a + b, 0n);
const S = Y - U;
assert.equal(triangular(7n), Y);
assert.equal(triangular(9n) - U, Y);
assert.equal(S, 11n);
assert.notEqual(Y % U, 0n);

const archivePath = process.argv[2] ?? join(__dirname, "../../cobertura_36t.json");
const archive = JSON.parse(readFileSync(archivePath, "utf8"));
const recordedPairs = archive.all_triangular_nonprime_pairs.filter((row) => row.Endpoint > 1);
const recordedLucasPairs = recordedPairs.filter((row) => {
    const b = BigInt(row.Endpoint);
    const t = BigInt(row.Index);
    const y = BigInt(row.Sum);
    const u = triangular(b) - y;
    const g = gcd(b - t, b + t + 1n);
    const remainder = (g * g - 1n) / 8n;
    assert.equal(y, triangular(t));
    return (y - remainder) % u === 0n;
});
assert.equal(recordedPairs.length, 20);
assert.equal(recordedLucasPairs.length, 0);
console.log(JSON.stringify({
    recurrenceModels: models,
    modelsWithSharpenedBound: refinedModels,
    repeatedPrimesAcrossFactors: sharedPrimeFactors,
    archivedLowerPairs: recordedPairs.length,
    archivedPairsInLucasBranch: recordedLucasPairs.length,
    actualTriple: { t: 7, b: 9, p: 11, U: 17, Y: 28, S: 11 },
}, null, 2));
