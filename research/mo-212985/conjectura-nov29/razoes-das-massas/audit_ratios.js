// Independent exact audit of the reduced slopes in scan_ratios.py.
// Run with Node.js 22+ and optionally pass the certificate path.
'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');

const lowerCutoff = 36_200_000_000_000n;
const maxDenominator = 128;
const maxRatio = 232;
const logScale = 10n ** 50n;
const logTerms = 60;
const powersOfTwo = Array.from({ length: 350 }, (_, k) => 1n << BigInt(k));

function ceilDivide(numerator, denominator) {
    return (numerator + denominator - 1n) / denominator;
}

function gcd(a, b) {
    while (b !== 0) {
        [a, b] = [b, a % b];
    }
    return a;
}

function atanhLogBounds(numerator, denominator) {
    assert(0n <= numerator && 3n * numerator <= denominator);
    const numeratorSquared = numerator * numerator;
    const denominatorSquared = denominator * denominator;
    let low = 0n;
    let high = 0n;
    let powerLow = logScale * numerator / denominator;
    let powerHigh = ceilDivide(logScale * numerator, denominator);
    for (let j = 0; j < logTerms; j++) {
        const exponent = BigInt(2 * j + 1);
        low += 2n * powerLow / exponent;
        high += ceilDivide(2n * powerHigh, exponent);
        powerLow = powerLow * numeratorSquared / denominatorSquared;
        powerHigh = ceilDivide(powerHigh * numeratorSquared, denominatorSquared);
    }
    // For 0 <= v <= 1/3 the omitted tail is at most 3*v^(2*logTerms+1).
    return [low, high + 3n * powerHigh];
}

const [logTwoLow, logTwoHigh] = atanhLogBounds(1n, 3n);
assert(693n * logScale < 1000n * logTwoLow);
assert(1000n * logTwoHigh < 694n * logScale);

function logBounds(value) {
    const exponent = value.toString(2).length - 1;
    const power = powersOfTwo[exponent];
    const [low, high] = atanhLogBounds(value - power, value + power);
    return [low + BigInt(exponent) * logTwoLow, high + BigInt(exponent) * logTwoHigh];
}

function compareToEnvelope(required, B, scaledLog, fourthNumerator) {
    // The coefficient of 1/log(B)^4 is fourthNumerator/80.
    const [z, scale] = [scaledLog, logScale];
    const numerator = B * B * (
        40n * scale * z ** 3n + 20n * scale ** 2n * z ** 2n +
        20n * scale ** 3n * z + fourthNumerator * scale ** 4n
    );
    return required * 80n * z ** 4n - numerator;
}

function inLogWindow(B, a, d, logLowerNumerator, logUpperNumerator) {
    const [low, high] = logBounds(B);
    const denominator = BigInt(1000 * d);
    const lowerTest = BigInt(logLowerNumerator) * logScale;
    const upperTest = BigInt(logUpperNumerator) * logScale;
    if (high * denominator <= lowerTest || low * denominator >= upperTest) {
        return null;
    }
    assert(low * denominator > lowerTest && high * denominator < upperTest,
        `Unresolved log-window boundary at (${B}, ${a}, ${d})`);
    return [low, high];
}

function classify(B, t, a, d, logInterval) {
    const [low, high] = logInterval;
    const Y = t * (t + 1n) / 2n;
    const required = B * (B + 1n) / 2n - Y;
    const A = BigInt(d) * Y - BigInt(a) * required;
    let status;
    if (compareToEnvelope(required, B, high, 12n) <= 0n) {
        status = 'below';
    } else if (compareToEnvelope(required, B, low, 53n) >= 0n) {
        status = 'above';
    } else {
        assert(compareToEnvelope(required, B, low, 12n) > 0n &&
            compareToEnvelope(required, B, high, 53n) < 0n,
        `Unresolved Axler envelope at (${B}, ${a}, ${d})`);
        status = 'open';
    }
    return { B, t, a, d, A, required, status };
}

function modelKey({ B, t, a, d }) {
    return `${a}/${d}/${B}/${t}`;
}

function readCertificate(file) {
    return JSON.parse(fs.readFileSync(file, 'utf8'), (_key, value, context) => {
        if (typeof value !== 'number') return value;
        assert(context && /^-?\d+$/.test(context.source), 'Node.js 22+ and integer JSON tokens required');
        return BigInt(context.source);
    });
}

function scan(reference) {
    let reducedFractions = 0;
    let rationalRoots = 0;
    let terms = 0;
    let beforeLog = 0;
    const statuses = { above: 0, below: 0, open: 0 };
    for (let d = 1; d <= maxDenominator; d++) {
        const maxG = Math.floor(Math.sqrt(9 * d));
        const lowerNorm = -7 * d;
        const upperNorm = 9 * d;
        for (let a = 29 * d + 1; a <= maxRatio * d; a++) {
            if (gcd(a, d) !== 1) continue;
            reducedFractions++;
            const radicand = a * (a + d);
            const root = Math.floor(Math.sqrt(radicand));
            if (root * root === radicand) {
                // Coprimality forces a=r² and a+d=s². A nonzero norm on the
                // full centers factors and has magnitude >= r*(2B+1) > 9d.
                // Norm zero forces both r,s odd, so d >= 4r+4, which would
                // imply a/d < d/16 <= 8. Check the actual pair is incompatible.
                const r = Math.floor(Math.sqrt(a));
                const s = Math.floor(Math.sqrt(a + d));
                assert(r * r === a && s * s === a + d &&
                    BigInt(r) * (2n * lowerCutoff + 1n) > 9n * BigInt(d));
                assert((r & s & 1) === 0);
                rationalRoots++;
                continue;
            }

            const logLowerNumerator = 1000 * a + 1499 * d;
            const logUpperNumerator = 1000 * a + 1521 * d;
            const lowerB = powersOfTwo[Math.floor(logLowerNumerator / (694 * d))];
            const upperB = powersOfTwo[Math.ceil(logUpperNumerator / (693 * d))];
            const lowerY = ceilDivide(2n * lowerB + 1n, BigInt(maxG));
            const upperY = 2n * upperB;
            const normA = BigInt(a);
            const normAD = BigInt(a + d);
            const normLimit = BigInt(upperNorm);

            // x/y is the reduced ratio (2t+1)/(2B+1), with removed gcd g.
            // A nonzero norm K gives
            // |sqrt(a/(a+d))-x/y| = |K|/((a+d)g²y²(sqrt(a/(a+d))+x/y)).
            // Since a+d>30d and sqrt(a/(a+d))>9/10, this is < 1/(2y²).
            // Thus Legendre's criterion accounts for every candidate in the window.
            let m = 0;
            let denominator = a + d;
            let priorX = 0n;
            let x = 1n;
            let priorY = 1n;
            let y = 0n;
            while (true) {
                const digit = Math.floor((root + m) / denominator);
                const digitBig = BigInt(digit);
                const nextX = priorX + digitBig * x;
                const nextY = priorY + digitBig * y;
                priorX = x;
                priorY = y;
                x = nextX;
                y = nextY;
                terms++;
                if (y >= upperY) break;
                m = digit * denominator - m;
                denominator = (radicand - m * m) / denominator;
                if (y < lowerY || (x & y & 1n) === 0n) continue;

                // Recompute the norm from the convergent, without using the
                // complete quotient denominator or alternating its sign.
                const norm = normAD * x * x - normA * y * y;
                if (norm === 0n || norm < -normLimit || norm > normLimit) continue;
                for (let g = 1; g <= maxG; g += 2) {
                    const K = Number(norm) * g * g;
                    if (K < lowerNorm || K > upperNorm || (K - d) % 8 !== 0) continue;
                    const B = (BigInt(g) * y - 1n) / 2n;
                    if (B <= lowerCutoff || B < lowerB || B >= upperB) continue;
                    const t = (BigInt(g) * x - 1n) / 2n;
                    assert(0n < t && t < B);
                    beforeLog++;
                    const logInterval = inLogWindow(B, a, d, logLowerNumerator, logUpperNumerator);
                    if (!logInterval) continue;
                    const row = classify(B, t, a, d, logInterval);
                    assert(BigInt(K - d) === 8n * row.A);
                    const key = modelKey(row);
                    const expected = reference.get(key);
                    assert(expected, `Model absent from reference or duplicated: ${key}`);
                    assert.equal(row.A, expected.A, `Signed remainder at ${key}`);
                    assert.equal(row.required, expected.required, `Required prime mass at ${key}`);
                    assert.equal(row.status, expected.status, `Axler classification at ${key}`);
                    reference.delete(key);
                    statuses[row.status]++;
                }
            }
        }
    }
    return { reducedFractions, rationalRoots, terms, beforeLog, ...statuses };
}

const certificatePath = process.argv[2] ?? path.join(__dirname, 'scan.json');
const certificate = readCertificate(certificatePath);
assert.equal(certificate.first_denominator, 1n);
assert.equal(certificate.last_denominator, BigInt(maxDenominator));
assert.equal(certificate.max_ratio, BigInt(maxRatio));
assert.equal(certificate.lower_exclusive, lowerCutoff);
const reference = new Map(certificate.rows.map(row => [modelKey(row), row]));
assert.equal(reference.size, certificate.rows.length);
const stats = scan(reference);
assert.equal(reference.size, 0, `Missing models: ${[...reference.keys()].slice(0, 5).join(', ')}`);
assert.equal(BigInt(stats.reducedFractions), certificate.stats.reduced_fractions);
assert.equal(BigInt(stats.rationalRoots), certificate.stats.rational_roots);
for (const key of ['above', 'below', 'open']) {
    assert.equal(BigInt(stats[key]), certificate.stats[key]);
}
console.log(`Exact agreement on all ${certificate.rows.length} post-log models.`);
console.log(JSON.stringify(stats));
