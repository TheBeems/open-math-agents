import assert from 'node:assert/strict';

// Run node verify-screen.mjs or node verify-screen.mjs --digits=20000.
// The arithmetic uses exact integers and requires no data files.
// Sources are the A361826 statement and the arc reduction in LTS PR #112110.
//   https://oeis.org/A361826
//   https://github.com/lefttosolve2/open-math-agents/pull/112110
//
// For an H2 root x, the equation gives x <= n^2. The arc with centre
// c = 2*pi*k > n^2 then gives 0 < t = c - x <= pi/2.
// Squaring the root equation gives delta = c - n^2 = t - n^2 sin(t)^2.
// The chord bound sin(t) >= 2*t/pi gives delta*n^2 <= pi^2/16 < 5/8.
// Also n^2/k >= 2*pi - pi/(2*k) >= 3*pi/2 > 4. Thus
// 0 < 2*pi - n^2/k < 5/(32*k^2). By Legendre, the reduced fraction p/q
// is a lower convergent of 2*pi since q <= k. Write n^2 = s*p and k = s*q.
// For the next full quotient u with integer part a, the error is
// 1/(q*(u*q + qPrevious)). Since u < a+1 and qPrevious <= q, it exceeds
// 1/((a+2)*q^2).
// Hence delta*n^2 > s^2*p/((a+2)*q), so 8*p*s^2 < 5*q*(a+2) is necessary.

const extended = process.argv[2] === '--digits=20000';
assert.equal(process.argv.length, extended ? 3 : 2, 'Run node verify-screen.mjs with optional --digits=20000.');
const decimalPlaces = extended ? 20_000 : 5_000;
const limitExponent = extended ? 4998 : 1249;
const scale = 10n ** BigInt(decimalPlaces);
const claimedLimit = 10n ** BigInt(limitExponent);

function arctanInterval(inverse) {
  let lower = 0n;
  let upper = 0n;
  let power = inverse;
  const square = inverse * inverse;

  for (let j = 0n; ; j += 1n) {
    const floor = scale / ((2n * j + 1n) * power);
    const positive = j % 2n === 0n;
    if (floor === 0n) {
      // The alternating remainder has the sign of this first omitted term.
      // Its absolute value after scaling is less than one.
      if (positive) upper += 1n;
      else lower -= 1n;
      return { lower, upper, terms: Number(j), firstOmittedPositive: positive };
    }

    if (positive) {
      lower += floor;
      upper += floor + 1n;
    } else {
      lower -= floor + 1n;
      upper -= floor;
    }
    power *= square;
  }
}

function commonConvergents(lower, upper) {
  let lowerNumerator = lower;
  let upperNumerator = upper;
  let lowerDenominator = scale;
  let upperDenominator = scale;
  let previousP = 1n;
  let olderP = 0n;
  let previousQ = 0n;
  let olderQ = 1n;
  const convergents = [];

  for (;;) {
    const lowerTerm = lowerNumerator / lowerDenominator;
    const upperTerm = upperNumerator / upperDenominator;
    if (lowerTerm !== upperTerm) {
      return { convergents, stop: { reason: 'different integer parts', lowerTerm, upperTerm } };
    }

    const p = lowerTerm * previousP + olderP;
    const q = lowerTerm * previousQ + olderQ;
    convergents.push({ term: lowerTerm, p, q });
    [previousP, olderP] = [p, previousP];
    [previousQ, olderQ] = [q, previousQ];

    const lowerRemainder = lowerNumerator % lowerDenominator;
    const upperRemainder = upperNumerator % upperDenominator;
    if (lowerRemainder === 0n || upperRemainder === 0n) {
      return { convergents, stop: { reason: 'rational endpoint terminates' } };
    }

    // Taking reciprocals of the positive fractional parts reverses the endpoints.
    [lowerNumerator, lowerDenominator, upperNumerator, upperDenominator] =
      [upperDenominator, upperRemainder, lowerDenominator, lowerRemainder];
  }
}

function integerSquareRoot(value) {
  if (value < 2n) return value;

  let current = 1n << BigInt(Math.ceil(value.toString(2).length / 2));
  let next = (current + value / current) / 2n;
  while (next < current) {
    current = next;
    next = (current + value / current) / 2n;
  }
  assert(current * current <= value && (current + 1n) ** 2n > value);
  return current;
}

const atan5 = arctanInterval(5n);
const atan239 = arctanInterval(239n);
// Machin's identity gives 2*pi = 32*arctan(1/5) - 8*arctan(1/239).
// The negative coefficient uses the opposite endpoint of its interval.
const lower = 32n * atan5.lower - 8n * atan239.upper;
const upper = 32n * atan5.upper - 8n * atan239.lower;
assert(lower > 0n && lower < upper);
assert.deepEqual([atan5.terms, atan239.terms, upper - lower],
  extended ? [14304, 4204, 491400n] : [3574, 1050, 122808n]);

const { convergents, stop } = commonConvergents(lower, upper);
assert.equal(convergents.length, extended ? 19461 : 4883);
assert.equal(stop.reason, 'different integer parts');

let checkedLowerConvergents = 0;
let testedMultipliers = 0;
let largestMultiplier = 0n;
const squareProducts = [];

// Zero-based even indices are the lower convergents. The multiplier bound
// requires the next partial quotient, so the final common term is excluded.
for (let index = 0; index + 1 < convergents.length; index += 2) {
  const { p, q } = convergents[index];
  const nextTerm = convergents[index + 1].term;
  assert(p * scale < q * lower);
  checkedLowerConvergents += 1;

  // Subtract one before integer division to encode the strict inequality.
  const maxMultiplier = integerSquareRoot((5n * q * (nextTerm + 2n) - 1n) / (8n * p));
  if (maxMultiplier > largestMultiplier) largestMultiplier = maxMultiplier;
  for (let multiplier = 1n; multiplier <= maxMultiplier; multiplier += 1n) {
    testedMultipliers += 1;
    const product = multiplier * p;
    const n = integerSquareRoot(product);
    if (n * n === product) squareProducts.push({ index, multiplier, n, k: multiplier * q });
  }
}

const uncheckedIndex = convergents.length - 1;
assert.equal(uncheckedIndex % 2, 0);
const uncheckedNumerator = convergents[uncheckedIndex].p;
// Later convergent numerators increase by the positive continued-fraction recurrence.
// A remaining square n^2 = s*p therefore has n^2 at least this first unchecked numerator.
assert.equal(uncheckedNumerator.toString().length, extended ? 9998 : 2499);
assert(claimedLimit ** 2n < uncheckedNumerator);
assert.deepEqual([checkedLowerConvergents, testedMultipliers, largestMultiplier],
  extended ? [9730, 2304, 32n] : [2441, 590, 32n]);
assert.deepEqual(squareProducts, []);

console.log(JSON.stringify({
  decimalPlaces,
  machinTerms: [atan5.terms, atan239.terms],
  firstOmittedSigns: [atan5, atan239].map(({ firstOmittedPositive }) => firstOmittedPositive ? '+' : '-'),
  twoPiScaledIntervalWidth: upper - lower,
  commonConvergents: convergents.length,
  stop,
  checkedLowerConvergents,
  testedMultipliers,
  largestMultiplier,
  squareProducts,
  firstUncheckedLowerConvergent: {
    index: uncheckedIndex,
    numeratorDigits: uncheckedNumerator.toString().length,
    numeratorLeadingDigits: uncheckedNumerator.toString().slice(0, 40),
  },
  excludedRange: `1 <= n <= 10^${limitExponent}`,
}, (_, value) => typeof value === 'bigint' ? value.toString() : value, 2));
