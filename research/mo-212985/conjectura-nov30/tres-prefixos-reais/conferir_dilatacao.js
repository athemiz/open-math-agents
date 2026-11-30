const assert = require('node:assert/strict');
const { execFileSync } = require('node:child_process');
const path = require('node:path');

const primesum = process.argv[2] || path.resolve(
  __dirname, '..', '..', 'primesum-1.8', 'primesum.exe',
);

function primesInRange(start, end) {
  const low = Math.max(2, Number(start));
  const high = Number(end);
  assert(Number.isSafeInteger(low) && Number.isSafeInteger(high) && high >= low);

  const root = Math.floor(Math.sqrt(high));
  const baseComposites = new Uint8Array(root + 1);
  const composites = new Uint8Array(high - low + 1);
  for (let factor = 2; factor <= root; factor++) {
    if (baseComposites[factor]) continue;
    for (let multiple = factor * factor; multiple <= root; multiple += factor) {
      baseComposites[multiple] = 1;
    }
    const first = Math.max(factor * factor, Math.ceil(low / factor) * factor);
    for (let multiple = first; multiple <= high; multiple += factor) {
      composites[multiple - low] = 1;
    }
  }

  const primes = [];
  for (let candidate = low; candidate <= high; candidate++) {
    if (!composites[candidate - low]) primes.push(BigInt(candidate));
  }
  return primes;
}

function sumAt(cutoff) {
  const results = ['--deleglise_rivat', '--lmo'].map((algorithm) => BigInt(
    execFileSync(primesum, [String(cutoff), algorithm, '--threads=1'], {
      encoding: 'utf8',
    }).trim(),
  ));
  assert.equal(results[0], results[1]);
  if (cutoff < 1000n) {
    const direct = primesInRange(2n, cutoff).reduce((total, prime) => total + prime, 0n);
    assert.equal(results[0], direct);
  }
  return results[0];
}

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function checkDiagonal({ B, p, q, r, U, V, G, jumps }) {
  assert.equal(sumAt(B), U);
  assert.equal(sumAt(p), V);
  assert.equal(B * (B + 1n) / 2n, U + V);
  assert.equal(gcd(U, V), G);

  const lowerStart = (r * B + p - 1n) / p;
  const lowerPrimes = primesInRange(lowerStart, B);
  const upperPrimes = primesInRange(r, p);
  assert.equal(lowerPrimes.at(-1), q);
  assert.equal(upperPrimes.at(-1), p);
  assert.equal(upperPrimes[0], r);

  const events = [
    ...lowerPrimes.map((prime) => ({ prime, cutoff: B, lower: true })),
    ...upperPrimes.map((prime) => ({ prime, cutoff: p, lower: false })),
  ];
  events.sort((a, b) => {
    const order = b.prime * a.cutoff - a.prime * b.cutoff;
    assert.notEqual(order, 0n);
    return order > 0n ? 1 : -1;
  });

  let lowerTail = 0n;
  let upperTail = 0n;
  let numerator = 0n;
  let crossings = 0;
  for (const { prime, cutoff, lower } of events) {
    const right = numerator;
    if (lower) lowerTail += prime;
    else upperTail += prime;
    numerator = U * upperTail - V * lowerTail;
    assert.notEqual(numerator, 0n);

    if (B > 1000n) {
      assert(lowerTail < U / G);
    } else if (lowerTail > 0n) {
      assert.notEqual(lowerTail % (U / G), 0n);
    }

    if ((lower && prime === q) || (!lower && prime === r)) {
      const expected = lower ? jumps.lower : jumps.upper;
      assert.deepEqual([numerator, right], expected);
      assert(numerator * right < 0n);
      crossings += 1;
      console.log(`${prime}/${cutoff}  ${numerator}  ${right}`);
    }
  }
  assert.equal(crossings, 2);
}

checkDiagonal({
  B: 9n, p: 11n, q: 7n, r: 7n, U: 17n, V: 28n, G: 1n,
  jumps: { upper: [110n, -9n], lower: [-9n, 187n] },
});

checkDiagonal({
  B: 414n, p: 967n, q: 409n, r: 947n, U: 14697n, V: 71208n, G: 207n,
  jumps: { upper: [13012227n, -905832n], lower: [-14912073n, 14211999n] },
});

checkDiagonal({
  B: 499848655087n, p: 2597969646739n, q: 499848655081n, r: 2597969645903n,
  U: 4727009382187794716334n, V: 120197329614203475099994n, G: 34n,
  jumps: {
    upper: [7935965499722050666547346298925180n, -4344661391100533168095350011354422n],
    lower: [-10957965973050523230196087138985566n, 49122507578936736393612385752183948n],
  },
});
