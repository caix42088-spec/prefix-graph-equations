'use strict';

// Run with Node.js 18 or later. No installation or input files are needed.
// The result encloses K in (2n-1)-I_N(n) ~ K(2n-1)((2n-1)^2-1)/N^2.
// This program evaluates the continuum integral in the proof. It does not
// extrapolate finite N values.

const assert = require('node:assert/strict');

const M = 2 ** 19;
const U = 2 ** 46;
const rounds = 45;
const H = M / 2;
const grid = BigInt(M);
const units = BigInt(U);
const squareGrid = grid * grid;
const integrationUnits = 1n << 85n;
const nodeSlope = 2n * units / grid;

function ceilDiv(num, den) {
  return (num + den - 1n) / den;
}

function floorSqrt(value) {
  // Floating point supplies an initial guess only. The two loops and the
  // final check use exact integers, so any finite nonnegative seed works.
  let root = BigInt(Math.trunc(Math.sqrt(Number(value))));
  while (root * root > value) root -= 1n;
  while ((root + 1n) * (root + 1n) <= value) root += 1n;
  assert(root * root <= value && (root + 1n) * (root + 1n) > value);
  return root;
}

function makeCurveBounds() {
  // f is constant on [1/2,infinity), concave, and has slopes in [0,2].
  // On [0,1/2], comparison with (2/pi) sin(pi*x) gives
  // 2*x*(1-2*x^2) <= f(x) <= 2*x.
  // Node arrays store integers exactly. Prefix sums use unsigned 64-bit
  // integers and all other products and divisions use unbounded BigInt.
  assert(2 * U < Number.MAX_SAFE_INTEGER);
  assert(units * BigInt(H + 1) / 2n < 1n << 64n);
  assert(units % (2n * grid) === 0n && (2n * units) % squareGrid === 0n);

  let lower = new Float64Array(H + 1);
  let upper = new Float64Array(H + 1);
  let nextLower = new Float64Array(H + 1);
  let nextUpper = new Float64Array(H + 1);
  const lowerPrefix = new BigUint64Array(H + 1);
  const upperPrefix = new BigUint64Array(H + 1);
  const remainder = new Array(H + 1);
  const rootScale = units / (2n * grid);
  const localScale = 2n * units / squareGrid;

  for (let i = 1; i <= H; i++) {
    const j = BigInt(i);
    upper[i] = Number(nodeSlope * j);
    const poly = 2n * units * j * squareGrid - 4n * units * j * j * j;
    lower[i] = Number(poly / (squareGrid * grid));

    // On a prefix [0,y], a concave function lies above its composite
    // trapezoid. The area excess is <= h^2/8 times its total slope drop.
    // A slope drop of size d at s in a grid cell [a,b] contributes
    // d*(s-a)*(b-s)/2. Integrating this formula proves the bound.
    // If y<=1/4, f'_-(y) >= (f(2y)-f(y))/y >= 2-32*y^2.
    // Thus the remainder is <= min(h^2/4,4*h^2*y^2), with h=1/M.
    // At node i, y=2*i/M. The code stores U^2 times this remainder.
    const localRoot = localScale * 2n * j;
    const root = localRoot < rootScale ? localRoot : rootScale;
    remainder[i] = root * root;
  }

  for (let round = 0; round < rounds; round++) {
    for (let i = 1; i <= H; i++) {
      lowerPrefix[i] = lowerPrefix[i - 1] + BigInt(lower[i]);
      upperPrefix[i] = upperPrefix[i - 1] + BigInt(upper[i]);
    }
    for (let i = 1; i <= H; i++) {
      const k = 2 * i;
      const pivot = Math.min(k, H);
      const flatCount = BigInt(2 * (k - pivot));
      // These integers equal 2*M*U times the corresponding trapezoids.
      const sumLo = 2n * lowerPrefix[pivot] - BigInt(lower[pivot])
        + flatCount * BigInt(lower[H]);
      const sumHi = 2n * upperPrefix[pivot] - BigInt(upper[pivot])
        + flatCount * BigInt(upper[H]);
      const radLo = rootScale * sumLo;
      const radHi = rootScale * sumHi + remainder[i];
      const lo = floorSqrt(radLo);
      const hiFloor = floorSqrt(radHi);
      const hi = hiFloor * hiFloor === radHi ? hiFloor : hiFloor + 1n;
      nextLower[i] = Math.max(lower[i], Number(lo));
      nextUpper[i] = Math.min(upper[i], Number(hi));
      assert(nextLower[i] <= nextUpper[i]);
    }
    [lower, nextLower] = [nextLower, lower];
    [upper, nextUpper] = [nextUpper, upper];
  }
  return {lower, upper};
}

function integralBounds(lower, upper) {
  // I=integral_0^{1/2} (1-f(x)/(2*x))^2 dx/x^3. Write h=1-f/(2*x).
  // The analytic bound 0<=h<=2*x^2 gives an integral <=2/M^2 on cell 0.
  const S = integrationUnits;
  let lo = 0n;
  let hi = ceilDiv(2n * S, squareGrid);

  for (let i = 1; i < H; i++) {
    const j = BigInt(i);
    const k = j + 1n;
    const j2 = j * j;
    const k2 = k * k;
    const denominator = 12n * nodeSlope * nodeSlope * j2 * j2 * k2 * k2;
    const w0 = (3n * k + j) * k2;
    const w1 = 2n * (j + k) * j * k;
    const w2 = (k + 3n * j) * j2;

    function integralOfLine(leftValue, rightValue, roundUp) {
      // A line bounding f makes h affine in z=1/x. The cell integral is
      // integral z*h(z)^2 dz between z=M/(i+1) and z=M/i. All weights
      // below are nonnegative. Both h endpoints must also be nonnegative
      // to square a lower bound for h. Zero remains valid otherwise.
      const d0 = nodeSlope * j - BigInt(leftValue);
      const d1 = nodeSlope * k - BigInt(rightValue);
      if (d0 < 0n || d1 < 0n) {
        assert(!roundUp);
        return 0n;
      }
      const numerator = S * squareGrid
        * (w0 * d0 * d0 + w1 * d0 * d1 + w2 * d1 * d1);
      return roundUp ? ceilDiv(numerator, denominator) : numerator / denominator;
    }

    // A chord through lower endpoint values is below the concave curve.
    // Extending the previous or the following chord gives an upper line.
    const lineFromLeft = integralOfLine(upper[i], 2 * upper[i] - lower[i - 1], false);
    const lineFromRight = integralOfLine(
      2 * upper[i + 1] - lower[Math.min(i + 2, H)], upper[i + 1], false
    );
    lo += lineFromLeft > lineFromRight ? lineFromLeft : lineFromRight;
    const fromChord = integralOfLine(lower[i], lower[i + 1], true);
    const fromSmallX = ceilDiv(2n * S * (2n * j + 1n), squareGrid);
    hi += fromChord < fromSmallX ? fromChord : fromSmallX;
  }
  return {lo, hi};
}

function logTwoBounds() {
  // 2*atanh(1/3) is a positive series for log(2). The residual after
  // forty terms is <=9/(4*81*3^81) by geometric comparison.
  const S = integrationUnits;
  let lo = 0n;
  let hi = 0n;
  for (let k = 0n; k < 40n; k++) {
    const degree = 2n * k + 1n;
    const den = degree * (3n ** degree);
    lo += 2n * S / den;
    hi += ceilDiv(2n * S, den);
  }
  hi += ceilDiv(9n * S, 4n * 81n * (3n ** 81n));
  return {lo, hi};
}

function decimal(value, digits) {
  const text = value.toString().padStart(digits + 1, '0');
  return text.slice(0, -digits) + '.' + text.slice(-digits);
}

function printedInterval(lo, hi, denominator, digits) {
  const scale = 10n ** BigInt(digits);
  return '[' + decimal(lo * scale / denominator, digits) + ', '
    + decimal(ceilDiv(hi * scale, denominator), digits) + ']';
}

function main() {
  const S = integrationUnits;
  const {lower, upper} = makeCurveBounds();
  const cLo = BigInt(lower[H]);
  const cHi = BigInt(upper[H]);
  const integral = integralBounds(lower, upper);
  const ln2 = logTwoBounds();
  // K = (A(C) + I/2)/(4*log(2)-1). A(c)=1-7*c/6+c^2/2
  // decreases for 0<=c<=1, so A(cHi/U) is the lower endpoint.
  function plateauNumerator(c) {
    return 6n * units * units - 7n * units * c + 3n * c * c;
  }
  const plateauDen = 6n * units * units;
  const numLo = S * plateauNumerator(cHi) / plateauDen + integral.lo / 2n;
  const numHi = ceilDiv(S * plateauNumerator(cLo), plateauDen)
    + ceilDiv(integral.hi, 2n);
  const denLo = 4n * ln2.lo - S;
  const denHi = 4n * ln2.hi - S;
  assert(numLo > 0n && denLo > 0n);
  const fifteen = 10n ** 15n;
  const boundLo = fifteen * numLo / denHi;
  const boundHi = ceilDiv(fifteen * numHi, denLo);
  const nine = 10n ** 9n;
  const roundedLo = (2n * nine * numLo + denHi) / (2n * denHi);
  const roundedHi = (2n * nine * numHi + denLo) / (2n * denLo);
  assert.equal(roundedLo, roundedHi);

  console.log('M=' + M + '  U=' + U + '  iterations=' + rounds);
  console.log('U*C in [' + cLo + ', ' + cHi + ']');
  console.log('I in ' + printedInterval(integral.lo, integral.hi, S, 17));
  console.log('K in [' + decimal(boundLo, 15) + ', ' + decimal(boundHi, 15) + ']');
  console.log('K rounded to nine decimals = ' + decimal(roundedLo, 9));
}

main();
