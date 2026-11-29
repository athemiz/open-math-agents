'use strict';

const assert = require('node:assert/strict');
const limit = 2_000_000;
const composite = new Uint8Array(limit + 1);
for (let n = 2; n * n <= limit; n++) {
    if (composite[n]) continue;
    for (let m = n * n; m <= limit; m += n) composite[m] = 1;
}

const primes = [];
const prefix = [];
const triangular = n => n * (n + 1) / 2;
const hits = [];
let mass = 0;
let t = 0;
for (let n = 2; n <= limit; n++) {
    if (composite[n]) continue;
    const index = primes.length;
    primes.push(n);
    mass += n;
    prefix.push(mass);
    while (triangular(t) < mass) t++;
    if (triangular(t) === mass) hits.push({ index, t });
}

let blocks = 0;
let labels = 0;
let accepted = 0;
for (const hit of hits) {
    const { index, t } = hit;
    const Y = prefix[index];
    for (let lag = -16; lag <= 16; lag++) {
        const adjacent = index + lag;
        if (!lag || adjacent < 0) continue;
        const block = Math.abs(prefix[adjacent] - Y);
        for (let offset = -16; offset <= 16; offset++) {
            const modulusIndex = index + offset;
            if (modulusIndex < 0) continue;
            const q = primes[modulusIndex];
            const E = block - Math.abs(lag) * q;
            const remaining = 2 * (q - Math.abs(E));
            if (Math.abs(E) >= t || remaining <= 0) continue;
            blocks++;
            for (let r = 0; (2 * t + 1) * r + r * r < remaining; r++) {
                for (const shift of r === 0 ? [0] : [-r, r]) {
                    if (t + shift < 0) continue;
                    const congruent = (triangular(t + shift) - prefix[adjacent]) % q === 0;
                    assert.equal(congruent, shift === 0 && E === 0);
                    labels++;
                    if (congruent) accepted++;
                }
            }
        }
    }
}

const index11 = primes.indexOf(11);
assert.equal(primes[index11 - 1], 7);
assert.equal(primes[index11 - 2], 5);
assert.equal(prefix[index11 - 2], triangular(4));
assert.equal(prefix[index11], triangular(7));
assert.equal(triangular(4) - triangular(7), -2 * 11 + (11 - 7));
assert.equal(triangular(4) - triangular(7), -2 * 7 - (11 - 7));

const falseIndex = primes.indexOf(1663);
const Y = prefix[falseIndex];
assert.equal(Y, 199_960);
assert(triangular(631) < Y && Y < triangular(632));
assert.equal((8 * Y + 1) % 1663, 1538);
assert.equal(798 * 798 % 1663, 1538);
assert.deepEqual(primes.slice(falseIndex - 3, falseIndex + 1), [1627, 1637, 1657, 1663]);
assert.equal(primes[falseIndex - 4], 1621);
assert.equal(prefix[falseIndex - 4], 193_376);
assert.equal((triangular(632) - prefix[falseIndex - 4]) % 1663, 0);
assert.equal(Y - prefix[falseIndex - 4] - 4 * 1663, -68);

console.log(JSON.stringify({ primes: primes.length, hits: hits.length, blocks, labels, accepted }));
