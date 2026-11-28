// Independent fixed-point check for M=3. Execute with Node.js.
// An interval endpoint x represents the rational x / scale.
const scale = 10n ** 45n;
const singleton = (x) => [x, x];
const integer = (x) => singleton(BigInt(x) * scale);

const assert = (condition, message = "interval invariant") => {
  if (!condition) throw new Error(message);
};
const ceilDiv = (x, y) => (x + y - 1n) / y;
const rational = (x, y) => {
  assert(x >= 0n && y > 0n);
  return [x * scale / y, ceilDiv(x * scale, y)];
};
const add = ([a, b], [c, d]) => [a + c, b + d];
const subtract = ([a, b], [c, d]) => [a - d, b - c];
const multiply = ([a, b], [c, d]) => {
  assert(a >= 0n && c >= 0n);
  return [a * c / scale, ceilDiv(b * d, scale)];
};
const divide = ([a, b], [c, d]) => {
  assert(a >= 0n && c > 0n);
  return [a * scale / d, ceilDiv(b * scale, c)];
};
const times = ([a, b], n) => {
  assert(n >= 0n);
  return [a * n, b * n];
};
const larger = (a, b) => a > b ? a : b;
const smaller = (a, b) => a < b ? a : b;

function isqrt(n) {
  assert(n >= 0n);
  if (n < 2n) return n;
  let y = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const next = (y + n / y) / 2n;
    if (next >= y) return y;
    y = next;
  }
}

function sqrt([a, b]) {
  const lo = isqrt(a * scale);
  const hi = isqrt(b * scale);
  return [lo, hi * hi === b * scale ? hi : hi + 1n];
}

function logSeries(z) {
  let power = z;
  const zSquared = multiply(z, z);
  let sum = integer(0);
  for (let i = 0n; i < 64n; i++) {
    sum = add(sum, divide(power, integer(2n * i + 1n)));
    power = multiply(power, zSquared);
  }
  // 2 * (1/3)^129 / (1 - 1/9) < 1/scale.
  return [2n * sum[0], 2n * sum[1] + 1n];
}

const logTwo = logSeries(rational(1n, 3n));

function logRational(x, y) {
  assert(x > 0n && y > 0n);
  if (x < y) {
    const [lo, hi] = logRational(y, x);
    return [-hi, -lo];
  }
  let exponent = BigInt(x.toString(2).length - y.toString(2).length);
  if (x < (y << exponent)) exponent--;
  const adjusted = y << exponent;
  assert(adjusted <= x && x < 2n * adjusted);
  const z = rational(x - adjusted, x + adjusted);
  return add(times(logTwo, exponent), logSeries(z));
}

const one = integer(1);

// Section 20, D_-(x) = x+x²/2+x³/2+(3/10)x⁴ and D_+ with 53/40.
function primeRatio(logarithm) {
  assert(logarithm[0] >= 29n * scale);
  const z = divide(one, logarithm);
  const z2 = multiply(z, z);
  const z3 = multiply(z2, z);
  const z4 = multiply(z2, z2);
  const common = add(z, divide(add(z2, z3), integer(2)));
  const lower = add(common, multiply(z4, rational(3n, 10n)));
  const upper = add(common, multiply(z4, rational(53n, 40n)));
  return [lower[0], upper[1]];
}

function rootBoundary(y, c, e) {
  // Positive root of c*x²+e*x = y, without cancellation.
  const discriminant = add(multiply(e, e), times(multiply(c, y), 4n));
  return divide(times(y, 2n), add(e, sqrt(discriminant)));
}

function quadraticRoot(y, c, e) {
  // The root increases with y and decreases with c and e.
  return [
    rootBoundary(singleton(y[0]), singleton(c[1]), singleton(e[1]))[0],
    rootBoundary(singleton(y[1]), singleton(c[0]), singleton(e[0]))[1],
  ];
}

function encloseW(t, b, epsilon) {
  const first = epsilon === 1 ? subtract(one, b) : add(one, b);
  const second = epsilon === 1 ? subtract(one, t) : add(one, t);
  const sum = add(sqrt(multiply(t, first)), sqrt(multiply(b, second)));
  return times(multiply(sum, sum), 9n);
}

function show(x) {
  const whole = x / scale;
  const digits = String(x % scale).padStart(45, "0");
  return `${whole}.${digits}`;
}

let closest = null;
let signsChecked = 0;
for (let j = 46; j <= 3000; j++) {
  const n = 3n << BigInt(j);
  const p = n - 1n;
  const inverseN = rational(1n, n);
  const logN = logRational(n, 1n);
  const pRatio = rational(p, n);
  const y = multiply(multiply(pRatio, pRatio), primeRatio(logRational(p, 1n)));
  const t = quadraticRoot(y, one, inverseN);
  let b = [larger(t[0], rational(33000000000000n, n)[0]), rational(1n, 5n)[1]];
  for (let round = 0; round < 5 && b[0] <= b[1]; round++) {
    const logB = add(logN, [logRational(b[0], scale)[0], logRational(b[1], scale)[1]]);
    const newB = quadraticRoot(y, subtract(one, primeRatio(logB)), inverseN);
    b = [larger(b[0], newB[0]), smaller(b[1], newB[1])];
  }
  if (b[0] > b[1]) continue;
  for (const epsilon of [-1, 1]) {
    const a = epsilon === 1 ? add(t, inverseN) : t;
    const c = epsilon === 1 ? add(b, inverseN) : b;
    const [lower, upper] = encloseW(a, c, epsilon);
    const rightInteger = ceilDiv(lower, scale);
    assert(rightInteger > upper / scale, `Integer W for j=${j}, sign=${epsilon}`);
    const margin = smaller(lower - (lower / scale) * scale, rightInteger * scale - upper);
    if (closest === null || margin < closest.margin) {
      closest = { j, epsilon, lower, upper, margin };
    }
    signsChecked++;
  }
}
assert(signsChecked > 0);
console.log({
  signsChecked,
  j: closest.j,
  epsilon: closest.epsilon,
  lower: show(closest.lower),
  upper: show(closest.upper),
  margin: show(closest.margin),
});
