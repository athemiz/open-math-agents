// Exact finite part of the mixed primitive factor exclusion.
'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const ceiling = 1n << 22n;

function oddFactors(value) {
    const result = [];
    for (let prime = 3n; prime * prime <= value; prime += 2n) {
        if (value % prime !== 0n) continue;
        let exponent = 0;
        while (value % prime === 0n) {
            value /= prime;
            exponent++;
        }
        result.push([prime, exponent]);
    }
    if (value > 1n) result.push([value, 1]);
    return result;
}

function exponentOfPower(value, base) {
    let exponent = 0;
    while (value % base === 0n) {
        value /= base;
        exponent++;
    }
    return value === 1n ? exponent : null;
}

function gcd(a, b) {
    return b === 0n ? a : gcd(b, a % b);
}

function row(q, beta, eta, gamma, delta, epsilon, J, L, W) {
    const numerator = 16n * L * W;
    const denominator = J ** 3n;
    const common = gcd(numerator, denominator);
    assert(numerator < denominator, 'unexpected survivor of F > 1');
    return {
        q: Number(q), beta, eta, gamma, delta, epsilon: Number(epsilon),
        J: Number(J), L: Number(L), W: Number(W),
        F: `${numerator / common}/${denominator / common}`,
    };
}

function forward() {
    let factorsWithinSizeBounds = 0;
    const rows = [];
    for (let delta = 1; delta <= 32; delta++) {
        const W = 1n << BigInt(delta);
        for (const epsilon of [-1n, 1n]) {
            for (const [q, valuation] of oddFactors(W - epsilon)) {
                for (let eta = 1, oddPart = q; eta <= valuation; eta++, oddPart *= q) {
                    for (let beta = 1, J = 2n * oddPart; J < ceiling && 2n * J < W; beta++, J *= 2n) {
                        if (J <= 116n) continue;
                        const L = W + epsilon * (J - 1n);
                        const limit = J ** 3n;
                        if (L <= 2n * J || L * L >= limit || W * W >= limit) continue;
                        factorsWithinSizeBounds++;
                        const gamma = exponentOfPower(L, q);
                        if (gamma === null) continue;
                        assert(gamma > eta);
                        rows.push(row(q, beta, eta, gamma, delta, epsilon, J, L, W));
                    }
                }
            }
        }
    }
    return { factorsWithinSizeBounds, rows };
}

function reverse() {
    const primeBound = Number(ceiling / 2n);
    const composite = new Uint8Array(primeBound);
    for (let prime = 2; prime * prime < primeBound; prime++) {
        if (composite[prime]) continue;
        for (let multiple = prime * prime; multiple < primeBound; multiple += prime) {
            composite[multiple] = 1;
        }
    }
    const rows = [];
    let mixedLowerFactors = 0;
    for (let odd = 3; odd < primeBound; odd += 2) {
        if (composite[odd]) continue;
        const q = BigInt(odd);
        for (let eta = 1, oddPart = q; 2n * oddPart < ceiling; eta++, oddPart *= q) {
            for (let beta = 1, J = 2n * oddPart; J < ceiling; beta++, J *= 2n) {
                if (J <= 116n) continue;
                mixedLowerFactors++;
                const limit = J ** 3n;
                for (let gamma = eta + 1, L = oddPart * q; L * L < limit; gamma++, L *= q) {
                    if (L <= 2n * J) continue;
                    for (const epsilon of [-1n, 1n]) {
                        const W = L - epsilon * (J - 1n);
                        if (W <= 2n * J || W * W >= limit || (W & (W - 1n)) !== 0n) continue;
                        const delta = W.toString(2).length - 1;
                        assert(delta <= 32);
                        rows.push(row(q, beta, eta, gamma, delta, epsilon, J, L, W));
                    }
                }
            }
        }
    }
    return { mixedLowerFactors, rows };
}

// Numerical comparisons used in the infinite-height cutoff.
assert(512n * 3n ** 51n > 1_000_000n * (4n * 51n) ** 9n);
assert(3n * 51n ** 9n > 52n ** 9n);
assert(2 * 982 < 2048);
assert((256 - 6) * 29 * 20 > 256 * 10 * 50);
assert(60 * 7 * 22 < 10 * 2048);

const first = forward();
const second = reverse();
const order = (left, right) => left.J - right.J;
assert.deepEqual(first.rows.sort(order), second.rows.sort(order));
assert.equal(first.rows.length, 2);
const report = {
    J_exclusive: Number(ceiling),
    maximum_delta: 32,
    forward_size_candidates: first.factorsWithinSizeBounds,
    reverse_lower_factors: second.mixedLowerFactors,
    survivors_before_F: first.rows,
    survivors_after_F: [],
};
const raw = JSON.stringify(report, null, 2) + '\n';
if (process.argv[2]) fs.writeFileSync(process.argv[2], raw);
process.stdout.write(raw);
