// A361826 R1.H2. All computations here use exact BigInts.
// For a root in a positive cosine arc centred above n², write n²/(2k)=p/q
// in lowest terms, g=gcd(n²,2k). Then p/q is a lower pi convergent, and
// its next partial quotient b satisfies 3g² < b+2, gp=n², and gq is even.

const digits = Number(process.argv[2] ?? 5000);
if (!Number.isSafeInteger(digits) || digits < 20) throw new Error('Supply at least 20 digits');
const denominator = 10n ** BigInt(digits);

function atanBounds(a, scale) {
  let lower = 0n;
  let upper = 0n;
  let power = a;
  const square = a * a;
  let positive = true;
  for (let odd = 1n; ; odd += 2n) {
    const term = scale / (odd * power);
    // At the first term smaller than 1/scale, the alternating remainder
    // has that term's sign and magnitude less than 1/scale.
    if (term === 0n) return positive ? [lower, upper + 1n] : [lower - 1n, upper];
    if (positive) {
      lower += term;
      upper += term + 1n;
    } else {
      lower -= term + 1n;
      upper -= term;
    }
    positive = !positive;
    power *= square;
  }
}

function commonContinuedFraction(lower, upper, scale) {
  const terms = [];
  let a = lower;
  let b = scale;
  let c = upper;
  let d = scale;
  while (b !== 0n && d !== 0n) {
    const first = a / b;
    const second = c / d;
    if (first !== second) break;
    terms.push(first);
    [a, b] = [b, a % b];
    [c, d] = [d, c % d];
  }
  return terms;
}

function floorSqrt(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const next = (x + n / x) / 2n;
    if (next >= x) return x;
    x = next;
  }
}

const [aLower, aUpper] = atanBounds(5n, denominator);
const [bLower, bUpper] = atanBounds(239n, denominator);
const piLower = 16n * aLower - 4n * bUpper;
const piUpper = 16n * aUpper - 4n * bLower;
const terms = commonContinuedFraction(piLower, piUpper, denominator);
if (terms.length < 3 || terms[0] !== 3n) throw new Error('Incomplete continued fraction');

let previousP = 0n;
let p = 1n;
let previousQ = 1n;
let q = 0n;
let multipliers = 0;
let lowerConvergents = 0;
let squareCases = 0;
let survivingSquares = 0;
let witnesses = 0;
for (const [j, coefficient] of terms.entries()) {
  [p, previousP] = [coefficient * p + previousP, p];
  [q, previousQ] = [coefficient * q + previousQ, q];
  if (j % 2 !== 0 || j + 1 === terms.length) continue;
  lowerConvergents++;
  const maxG = floorSqrt((terms[j + 1] + 1n) / 3n);
  for (let g = 1n; g <= maxG; g++) {
    multipliers++;
    const arcDenominator = g * q;
    if (arcDenominator % 2n !== 0n) continue;
    const square = g * p;
    const n = floorSqrt(square);
    if (n * n !== square) continue;
    squareCases++;
    const distanceLower = arcDenominator * piLower - square * denominator;
    const distanceUpper = arcDenominator * piUpper - square * denominator;
    // The geometric upper bound is pi²/(16 n²) < 5/(8n²).
    if (8n * square * distanceLower >= 5n * denominator) continue;
    survivingSquares++;
    const witness = distanceUpper * 4n * square < denominator;
    if (witness) witnesses++;
    console.log(JSON.stringify({n: String(n), k: String(arcDenominator / 2n), index: j,
      witness, distanceLower: String(distanceLower), distanceUpper: String(distanceUpper), digits}));
  }
}

// Any forbidden root has p/q >= 3*pi/4 > 2, hence q < n²/2.
// The final common convergent was not tested, so n² <= 2q_final suffices.
const nBound = floorSqrt(2n * q);
console.log(JSON.stringify({digits, intervalWidthNumerator: String(piUpper - piLower),
  continuedFractionPrefix: terms.length, lowerConvergents, multipliers, squareCases, survivingSquares, witnesses,
  firstUntestedDenominatorDigits: q.toString().length,
  certifiedPowerOfTenExponent: nBound.toString().length - 1,
  nBound: String(nBound)}));
