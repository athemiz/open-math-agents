'use strict';

const assert = require('node:assert/strict');
const gcd = (a, b) => b ? gcd(b, a % b) : a;
const triangular = n => n * (n + 1) / 2;

function prime(n) {
    if (n < 2) return false;
    for (let divisor = 2; divisor * divisor <= n; divisor++) {
        if (n % divisor === 0) return false;
    }
    return true;
}

function valuations(n) {
    let v = 0;
    while (n % 2n === 0n) {
        v++;
        n /= 2n;
    }
    return v;
}

function determinant(matrix) {
    const n = matrix.length;
    let previous = 1n;
    let sign = 1n;
    for (let k = 0; k < n - 1; k++) {
        const pivot = matrix.findIndex((row, index) => index >= k && row[k] !== 0n);
        assert(pivot >= k);
        if (pivot !== k) {
            [matrix[k], matrix[pivot]] = [matrix[pivot], matrix[k]];
            sign = -sign;
        }
        const scale = matrix[k][k];
        for (let i = k + 1; i < n; i++) {
            for (let j = k + 1; j < n; j++) {
                const entry = scale * matrix[i][j] - matrix[i][k] * matrix[k][j];
                assert.equal(entry % previous, 0n);
                matrix[i][j] = entry / previous;
            }
            matrix[i][k] = 0n;
        }
        previous = scale;
    }
    return sign * matrix[n - 1][n - 1];
}

function checkDeterminants() {
    const factors = [[3n, 8], [5n, 6], [7n, 4], [11n, 4], [13n, 2]];
    let norm = 1n;
    let divisors = [1n];
    for (const [p, exponent] of factors) {
        norm *= p ** BigInt(exponent);
        divisors = divisors.flatMap(a => Array.from({ length: exponent + 1 }, (_, j) => a * p ** BigInt(j)));
    }
    divisors = divisors.filter(a => a % 8n === 1n).sort((a, b) => a < b ? -1 : 1);
    for (const m of [3, 5, 7, 11, 21, 31]) {
        const k = (m - 1) / 2;
        const D = BigInt(k * m);
        const offset = Math.floor((divisors.length - m) / 3);
        const points = divisors.slice(offset, offset + m);
        const rows = points.map(a => [
            ...Array.from({ length: k }, (_, j) => (norm / a) ** BigInt(k - j)),
            ...Array.from({ length: k + 1 }, (_, j) => a ** BigInt(j)),
        ]);
        const actual = determinant(rows);
        let vandermonde = 1n;
        let factorial = 1n;
        let factorialValuationSum = 0;
        for (let j = 1; j < m; j++) {
            factorial *= BigInt(j);
            factorialValuationSum += valuations(factorial);
            for (let i = 0; i < j; i++) vandermonde *= points[j] - points[i];
        }
        const product = points.reduce((x, y) => x * y, 1n);
        assert.equal(actual * product ** BigInt(k), norm ** BigInt(k * (k + 1) / 2) * vandermonde);
        assert(valuations(actual) >= 3 * Number(D) + factorialValuationSum);
        const width = points.at(-1) - points[0];
        assert(vandermonde ** 2n * 4n ** (2n * D) <=
            BigInt(m) ** BigInt(m) * 2n ** BigInt(2 * (m - 1)) * width ** (2n * D));
    }
    return 6;
}

function checkFiniteModels() {
    let pairs = 0;
    let primeSteps = 0;
    let productSquares = 0;
    for (let N = 2; N <= 1600; N += 2) {
        const cuts = [];
        for (let h = 1; h * h < N; h++) {
            if (N % h || (h + N / h) % 2 === 0) continue;
            const J = N / h;
            const B = (J + h - 1) / 2;
            const t = (J - h - 1) / 2;
            assert.equal(triangular(B) - triangular(t), N / 2);
            cuts.push({ h, J, B, t });
        }
        cuts.sort((a, b) => a.B - b.B);
        const models = [];
        for (let A = 1; A < N; A++) {
            if (N * N % A) continue;
            const D = N * N / A;
            const rawS = A + D - 2 * N - 1;
            if (rawS < 0 || rawS % 8) continue;
            const S = rawS / 8;
            assert.equal((8 * S + 1) * (8 * S + 4 * N + 1), (D - A) ** 2);
            const dyadic = 2 ** (2 * valuations(BigInt(N)));
            const a = A % 2 ? A : A / dyadic;
            const d = D % 2 ? D : D / dyadic;
            assert(Number.isInteger(a) && Number.isInteger(d));
            assert(a % 8 === 1 && d % 8 === 1 && a * d === N * N / dyadic);
            models.push({ A, S });
            productSquares++;
        }
        for (let i = 0; i < cuts.length; i++) {
            const { h, J, B, t } = cuts[i];
            for (const next of cuts.slice(i + 1)) {
                const d = h - next.h;
                const k = next.J - J;
                const H = next.B - B;
                const c = gcd(h, next.h);
                const v = next.h / c;
                assert.equal(d * J, k * (h - d));
                assert.equal(H, (k - d) / 2);
                assert.equal(next.t - t, (k + d) / 2);
                assert.equal(d * d + (J - h + 2 * H) * d, 2 * H * h);
                assert.equal(J % v, 0);
                assert.equal(gcd(v, h / c), 1);
                pairs++;
            }
            const Y = triangular(t);
            for (const { A, S } of models) {
                const r = Math.abs(S - Y);
                const e = Math.abs(A - h * h);
                if (!(0 < e && e < r) || !prime(r)) continue;
                const c = gcd(e, h * h);
                assert.equal(8 % (e / c), 0);
                if (h % 2) {
                    assert([1, 8].includes(e / c));
                } else if (e % 2 === 0) {
                    assert(valuations(BigInt(e)) > 2 * valuations(BigInt(h)));
                }
                primeSteps++;
            }
        }
    }
    return { pairs, productSquares, primeSteps };
}

const determinants = checkDeterminants();
assert(999n * 20n > 101n * 63n * 3n);
assert(32n * 100n * 50n ** 4n > 47n * 4n * 101n ** 4n);
const primeSumsThroughThirteen = Array.from({ length: 12 }, (_, i) => i + 2)
    .filter(prime).map((_, i, all) => all.slice(0, i + 1).reduce((a, b) => a + b));
assert.deepEqual(primeSumsThroughThirteen.slice(-3), [17, 28, 41]);
for (const S of [17, 41]) {
    const value = (8 * S + 1) * (8 * (S + 17) + 1);
    assert(!Number.isInteger(Math.sqrt(value)));
}
console.log(JSON.stringify({ determinants, ...checkFiniteModels() }));
