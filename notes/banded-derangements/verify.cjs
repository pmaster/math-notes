// Exact recurrence degrees for permutations with 1 <= |pi(i)-i| <= k.
// Run with Node.js, for example: node verify.cjs 7 8 9
'use strict';
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const prime = 65521;
const residues = new Uint32Array(prime);
for (let i = 1; i < prime; ++i) {
  residues[i] = i === 1 ? 1 : prime - (Math.floor(prime / i) * residues[prime % i]) % prime;
  assert.equal(i * residues[i] % prime, 1);
}
function build(k) {
  const width = 1 << k, pop = new Uint8Array(width);
  const ids = new Int32Array(width * width).fill(-1), pairs = [];
  for (let a = 1; a < width; ++a) pop[a] = pop[a >> 1] + (a & 1);
  for (let a = 0; a < width; ++a) for (let b = 0; b <= a; ++b) {
    if (pop[a] !== pop[b]) continue;
    ids[a * width + b] = ids[b * width + a] = pairs.length;
    pairs.push([a, b]);
  }
  function choices(a) {
    if (a & (width >> 1)) return [width >> 1];
    const out = [0];
    for (let rem = a; rem; rem &= rem - 1) out.push(rem & -rem);
    return out;
  }
  const opts = Array.from({length: width}, (_, a) => choices(a));
  const edges = [], starts = [];
  for (const [a, b] of pairs) {
    starts.push(edges.length);
    for (const i of opts[a]) for (const j of opts[b]) {
      const aa = 2 * (a ^ i) + (j === 0), bb = 2 * (b ^ j) + (i === 0);
      const z = ids[aa * width + bb];
      assert(z >= 0);
      edges.push(z);
    }
  }
  starts.push(edges.length);
  return [Int32Array.from(starts), Int32Array.from(edges)];
}
function terms(starts, edges, d) {
  const result = new Uint32Array(2*d);
  let v = new Uint32Array(d), w = new Uint32Array(d);
  v[0] = 1;
  for (let t = 0; t < result.length; ++t) {
    result[t] = v[0];
    if (t + 1 === result.length) break;
    for (let i = 0; i < d; ++i) {
      let value = 0;
      for (let j = starts[i]; j < starts[i+1]; ++j) value += v[edges[j]];
      w[i] = value % prime;
    }
    [v, w] = [w, v];
  }
  return result;
}
function connection(s) {
  let q = [1], b = [1], len = 0, shift = 1, last = 1;
  for (let n = 0; n < s.length; ++n) {
    let discrepancy = s[n];
    for (let j = 1; j <= len; ++j) discrepancy += (q[j] || 0) * s[n-j];
    discrepancy %= prime;
    if (discrepancy === 0) { ++shift; continue; }
    const update = 2*len <= n, prev = update ? q.slice() : undefined;
    const factor = (prime - discrepancy) * residues[last] % prime;
    while (q.length < b.length + shift) q.push(0);
    for (let j = 0; j < b.length; ++j) q[j+shift] = (q[j+shift] + factor*b[j]) % prime;
    if (update) { len = n+1-len; b = prev; last = discrepancy; shift = 1; }
    else ++shift;
  }
  while (q.length && q.at(-1) === 0) q.pop();
  return q;
}
function coprime(a, b) {
  a = a.slice(); b = b.slice();
  while (b.length > 0) {
    const inv = residues[b[b.length-1]];
    while (a.length >= b.length) {
      const d = a.length - b.length, c = (prime-a[a.length-1])*inv % prime;
      for (let j = 0; j < b.length; ++j) a[d+j] = (a[d+j]+c*b[j]) % prime;
      while (a.length && a[a.length-1] === 0) a.pop();
    }
    [a, b] = [b, a];
  }
  return a.length === 1;
}
function run(k) {
  assert(Number.isInteger(k) && k >= 1 && k <= 10);
  const [starts, edges] = build(k), d = starts.length-1;
  // Even the longest convolution sums are exact JavaScript integers.
  assert((d+1)*(prime-1)**2 < Number.MAX_SAFE_INTEGER);
  const s = terms(starts, edges, d), q = connection(s), numerator = [];
  for (let t = 0; t < 2*d; ++t) {
    let z = 0;
    for (let j = 0; j < q.length && j <= t; ++j) z += q[j]*s[t-j];
    if (t < d) numerator.push(z % prime);
    else assert.equal(z % prime, 0);
  }
  while (numerator.length && numerator.at(-1) === 0) numerator.pop();
  assert(coprime(numerator,q)); assert.equal(q[0],1);
  assert.equal(q.length-1, d);
  console.log(JSON.stringify({k,d,edges:edges.length,prime,prefix:Array.from(s.slice(0,12)),
    numeratorDegree:numerator.length-1,denominatorDegree:q.length-1,leading:q.at(-1),
    termsHash:crypto.createHash('sha256').update(s.join(',')).digest('hex'),
    denominatorHash:crypto.createHash('sha256').update(q.join(',')).digest('hex')}));
}
for (const k of process.argv.slice(2)) run(Number(k));
