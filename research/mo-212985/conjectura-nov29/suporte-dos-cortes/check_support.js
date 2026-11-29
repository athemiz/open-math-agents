'use strict';

const assert = require('node:assert/strict');
const primes = [];
function isPrime(n) {
    if (n < 2) return false;
    for (let k = 2; k * k <= n; k++) if (n % k === 0) return false;
    return true;
}
for (let n = 3; n < 8194; n += 2) if (isPrime(n)) primes.push(BigInt(n));

function isPositivePower(number, base) {
    if (number < base) return false;
    while (number % base === 0n) number /= base;
    return number === 1n;
}

function checkPowers({ name, A, pair, root, multiplier }) {
    const [hc, jc, wc, lc] = pair;
    const ceiling = root * root;
    const hMax = multiplier * (root + 1n);
    const forward = new Set();
    const reverse = new Set();
    let pairs = 0;
    const record = (set, h, J, L, W) => set.add(`${h},${J},${L},${W}`);
    for (const a of A) {
        if (a * hc > hMax) break;
        for (let h = hc * a; h <= hMax; h *= a) {
            for (const b of primes) {
                if (lc * b >= jc * root) break;
                if (a === b) continue;
                for (let J = jc * b; J < ceiling * h; J *= b) {
                    if (J <= 116n * h) continue;
                    pairs++;
                    const squaredLimit = J ** 3n;
                    for (let L = (J / jc) * lc * b; h * L * L < squaredLimit; L *= b) {
                        if (L <= 2n * J) continue;
                        for (const W of [L - (J - h), L + (J - h)]) {
                            if (W <= 2n * J || h * W * W >= squaredLimit || W % wc) continue;
                            if (isPositivePower(W / wc, a)) record(forward, h, J, L, W);
                        }
                    }
                    for (let W = (h / hc) * wc * a; h * W * W < squaredLimit; W *= a) {
                        if (W <= 2n * J) continue;
                        for (const L of [W - (J - h), W + (J - h)]) {
                            if (L <= 2n * J || h * L * L >= squaredLimit || L % lc) continue;
                            if (isPositivePower(L / lc, b)) record(reverse, h, J, L, W);
                        }
                    }
                }
            }
        }
    }
    assert.deepEqual(forward, reverse, name);
    assert.equal(forward.size, 0, name);
    return { name, pairs, surviving: forward.size };
}

const supportRows = [
    { name: '2 and one odd prime', A: [2n], pair: [1n, 1n, 1n, 1n], root: 256n, multiplier: 1n },
    { name: 'odd h, same parity', A: primes, pair: [1n, 2n, 1n, 2n], root: 256n, multiplier: 1n },
    { name: 'even h, same parity', A: primes, pair: [2n, 1n, 2n, 1n], root: 256n, multiplier: 1n },
    { name: 'odd h, switched parity', A: primes, pair: [1n, 2n, 2n, 1n], root: 256n, multiplier: 2n },
    { name: 'even h, switched parity', A: primes, pair: [2n, 1n, 1n, 2n], root: 4096n, multiplier: 2n },
].map(checkPowers);

for (const [k, dilation] of [[16n, 1n], [24n, 8n]]) {
    const R = 2n ** k;
    const root = 2n ** (k / 2n);
    assert(21n * k * 100n < R); // 3 log(R)/R < 1/1000.
    const numerator = 4n * (10n + 63n * k) + (200n + 21n * k) * root;
    assert(dilation * 16000n * numerator < 999n * 40n * R);
}

const gcd = (a, b) => b ? gcd(b, a % b) : a;
function checkPrimeDisplacements() {
    let factorizations = 0;
    let eTests = 0;
    for (let U = 1; U <= 9999; U++) {
        let oddPart = U;
        while (oddPart % 2 === 0) oddPart /= 2;
        let supported = oddPart === 1;
        for (let p = 3; p <= oddPart && !supported; p += 2) {
            if (oddPart % p) continue;
            while (oddPart % p === 0) oddPart /= p;
            supported = oddPart === 1;
            break;
        }
        if (!supported) continue;
        const N = 2 * U;
        for (let h = 10; h * h < N; h++) {
            if (N % h) continue;
            const J = N / h;
            if ((h + J) % 2 === 0) continue;
            const t = (J - h - 1) / 2;
            const Y = t * (t + 1) / 2;
            factorizations++;
            for (let e = 9; e < h; e++) {
                const c = gcd(e, h * h);
                const s = e / c;
                if (8 % s !== 0) continue;
                for (const A of [h * h - e, h * h + e]) {
                    eTests++;
                    if (N * N % A) continue;
                    const D = N * N / A;
                    const raw = A + D - 2 * N - 1;
                    if (raw < 0 || raw % 8) continue;
                    const distance = Math.abs(raw / 8 - Y);
                    assert(distance <= e || !isPrime(distance), `Model with prime jump ${U}, ${h}, ${J}, ${e}`);
                }
            }
        }
    }
    return { factorizations, eTests };
}

console.log(JSON.stringify({ supportRows, ...checkPrimeDisplacements() }));
