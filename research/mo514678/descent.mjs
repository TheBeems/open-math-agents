// Finite inputs for the 2-isogeny descent in the accompanying proof.
import assert from 'node:assert/strict';

function residue(value, modulus) {
  return ((value % modulus) + modulus) % modulus;
}

function checkQuartic(a, b, d, modulus) {
  const squares = new Set(Array.from({length: modulus}, (_, w) => residue(w*w, modulus)));
  let tested = 0;
  for (let u = 0; u < modulus; u++) {
    for (let v = 0; v < modulus; v++) {
      if (u % 2 === 0 && v % 2 === 0) continue;
      const value = d*u**4 + a*u*u*v*v + (b/d)*v**4;
      assert(Number.isSafeInteger(value));
      assert(!squares.has(residue(value, modulus)), `unexpected solution at ${u}, ${v}`);
      tested++;
    }
  }
  return tested;
}

function countCurve(p) {
  let points = 1; // point at infinity
  for (let x = 0; x < p; x++) {
    for (let y = 0; y < p; y++) {
      if (residue(y*y - x*(x-1)*(x+15), p) === 0) points++;
    }
  }
  return points;
}

const first = checkQuartic(14, -15, -1, 16);
const dual = checkQuartic(-28, 256, 2, 256);
assert.equal(first, 192);
assert.equal(dual, 49152);
assert.equal(countCurve(7), 8);
assert.equal(countCurve(11), 16);
console.log(`No primitive square residues in ${first} pairs mod 16 or ${dual} pairs mod 256.`);
console.log('Point counts including infinity: 8 mod 7, 16 mod 11.');
