const assert = require("node:assert/strict");
const { createHash } = require("node:crypto");

const scale = 10n ** 24n;
const logTwoLower = 693147180559945309417232n;
const logTwoUpper = logTwoLower + 1n;
const frontier = 36200000000000n;

function ceilDivide(a, b) {
    return (a + b - 1n) / b;
}

function checkLogTwo() {
    // A finer grid keeps accumulated interval rounding away from the endpoints.
    const fineScale = scale * 1000n;
    let lower = 0n;
    let upper = 0n;
    for (let k = 0n; k < 35n; k++) {
        const denominator = (2n * k + 1n) * 3n ** (2n * k + 1n);
        lower += 2n * fineScale / denominator;
        upper += ceilDivide(2n * fineScale, denominator);
    }
    // The geometric bound on the tail, omitting its odd denominators.
    upper += ceilDivide(9n * fineScale, 4n * 3n ** 71n);
    assert(lower >= 1000n * logTwoLower && upper <= 1000n * logTwoUpper);
}

function exponentialBounds(numerator, denominator) {
    const scaledLower = numerator * scale / denominator;
    const scaledUpper = ceilDivide(numerator * scale, denominator);
    const shift = scaledLower / logTwoUpper;
    const residualLower = scaledLower - shift * logTwoUpper;
    const residualUpper = scaledUpper - shift * logTwoLower;
    assert(0n <= residualLower && residualUpper <= scale);

    let termLower = scale;
    let termUpper = scale;
    let sumLower = scale;
    let sumUpper = scale;
    for (let k = 1n; k <= 30n; k++) {
        termLower = termLower * residualLower / (k * scale);
        termUpper = ceilDivide(termUpper * residualUpper, k * scale);
        sumLower += termLower;
        sumUpper += termUpper;
    }
    // For 0 <= r <= 1, the tail after degree 30 is less than 2 / 31!.
    sumUpper += 1n;
    return [(sumLower << shift) / scale, ceilDivide(sumUpper << shift, scale)];
}

function gcd(a, b) {
    while (b !== 0) {
        [a, b] = [b, a % b];
    }
    return a;
}

function squarefree(a) {
    for (let divisor = 2; divisor * divisor <= a; divisor++) {
        if (a % (divisor * divisor) === 0) {
            return false;
        }
    }
    return true;
}

function floorSquareRoot(a) {
    const root = Math.floor(Math.sqrt(a));
    assert(root * root <= a && (root + 1) * (root + 1) > a);
    return root;
}

function reducedRatios(maximumD, maximumRoot) {
    const ratios = [];
    for (let da = 1; da <= maximumD; da++) {
        for (let db = 1; da * db <= maximumD; db++) {
            const D = da * db;
            if (D === 1 || !squarefree(D)) {
                continue;
            }
            for (let u = 1; u <= maximumRoot; u++) {
                const a = da * u * u;
                const numerator = 742 * a;
                const denominator = 767 * db;
                const quotient = Math.floor(numerator / denominator);
                assert(quotient * denominator <= numerator && (quotient + 1) * denominator > numerator);
                const start = floorSquareRoot(quotient) + 1;
                for (let v = start; db * v * v < a; v++) {
                    const b = db * v * v;
                    if (767 * b > 742 * a && gcd(a, b) === 1) {
                        ratios.push({ D, da, db, u, v, a, b });
                    }
                }
            }
            for (let v = 1; v <= maximumRoot; v++) {
                const b = db * v * v;
                const quotient = Math.floor(b / da);
                assert(quotient * da <= b && (quotient + 1) * da > b);
                const start = Math.max(maximumRoot + 1, floorSquareRoot(quotient) + 1);
                for (let u = start; 742 * da * u * u < 767 * b; u++) {
                    const a = da * u * u;
                    if (a > b && gcd(a, b) === 1) {
                        ratios.push({ D, da, db, u, v, a, b });
                    }
                }
            }
        }
    }
    return ratios.sort((x, y) => x.D - y.D || x.a - y.a || x.b - y.b);
}

function possibleCutoffs(ratio) {
    const a = BigInt(ratio.a);
    const b = BigInt(ratio.b);
    const m = a - b;
    const lower = exponentialBounds(2n * a + m, 2n * m)[0];
    const upper = exponentialBounds(50n * a + 26n * m, 50n * m)[1];
    const xLower = 2n * (lower > frontier ? lower : frontier) + 1n;
    const xUpper = 2n * upper + 1n;
    const divisors = [];
    for (let g = 1n; g * g <= m; g += 2n) {
        if (m % (g * g) === 0n) {
            divisors.push(g);
        }
    }
    const minDenominator = xLower / divisors[divisors.length - 1];
    const radicand = a * b;
    // The stated parameter caps keep this particular square root exact.
    assert(radicand <= BigInt(Number.MAX_SAFE_INTEGER));
    const root = BigInt(Math.floor(Math.sqrt(Number(radicand))));
    assert(root * root < radicand && (root + 1n) ** 2n > radicand);

    // Convergents [a_0; a_1, ...] of sqrt(ab)/a = sqrt(b/a).
    let P = 0n;
    let Q = a;
    let y0 = 0n;
    let y1 = 1n;
    let x0 = 1n;
    let x1 = 0n;
    let count = 0;
    const survivors = [];
    while (true) {
        const digit = (root + P) / Q;
        const y = digit * y1 + y0;
        const x = digit * x1 + x0;
        if (x > xUpper) {
            break;
        }
        count++;
        if (x >= minDenominator && x % 2n === 1n && y % 2n === 1n) {
            const norm = a * y * y - b * x * x;
            for (const g of divisors) {
                const fullX = g * x;
                if (fullX > xLower && fullX < xUpper && g * g * norm === m) {
                    survivors.push({ ...ratio, B: String((fullX - 1n) / 2n), t: String((g * y - 1n) / 2n) });
                }
            }
        }
        P = digit * Q - P;
        Q = (radicand - P * P) / Q;
        assert(Q > 0n);
        [y0, y1] = [y1, y];
        [x0, x1] = [x1, x];
    }
    return { count, survivors };
}

const maximumRoot = Number(process.argv[2] || "20");
const maximumD = Number(process.argv[3] || "97");
assert(Number.isInteger(maximumRoot) && maximumRoot > 0 && maximumRoot <= 200);
assert(Number.isInteger(maximumD) && maximumD > 1 && maximumD <= 1000);
checkLogTwo();
assert(exponentialBounds(156n, 5n)[1] < frontier);

const ratios = reducedRatios(maximumD, maximumRoot);
const ledger = createHash("sha256");
let convergents = 0;
const survivors = [];
for (const ratio of ratios) {
    const result = possibleCutoffs(ratio);
    ledger.update([ratio.D, ratio.a, ratio.b, ratio.u, ratio.v, result.count].join(",") + "\n");
    convergents += result.count;
    survivors.push(...result.survivors);
}
process.stdout.write(JSON.stringify({
    maximumRoot,
    maximumD,
    ratios: ratios.length,
    convergents,
    ledgerSha256: ledger.digest("hex"),
    survivors,
}, null, 2) + "\n");
