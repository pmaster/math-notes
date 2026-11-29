// Independent transfer: add one row while tracking occupied columns in a moving window.
// Produces a digest of the first 2d coefficients for comparison with verify.cjs.
'use strict';
const assert = require('node:assert/strict');
const crypto = require('node:crypto');
function run(k) {
  assert(Number.isInteger(k) && k >= 1 && k <= 10);
  const bits = 2*k, upper = 2**bits, central = 2**k, init = central-1;
  const ids = new Int32Array(upper).fill(-1), masks = [];
  for (let mask=0; mask<upper; ++mask) {
    let n=0;
    for(let z=mask; z; z &= z-1) ++n;
    if(n===k) { ids[mask]=masks.length; masks.push(mask); }
  }
  const edges=[], starts=[];
  for(const a of masks) {
    starts.push(edges.length);
    let choices= (a & 1) ? ((2*upper-1) ^ (a | central)) : 1;
    while(choices) {
      const bit=choices & -choices; choices ^= bit;
      const z=ids[(a | bit) >> 1]; assert(z>=0); edges.push(z);
    }
  }
  starts.push(edges.length);
  const off=Int32Array.from(starts), to=Int32Array.from(edges), D=masks.length;
  const d=(D+central)/2, s=new Uint32Array(2*d);
  let v=new Uint32Array(D), w=new Uint32Array(D);
  v[ids[init]]=1;
  for(let t=0;t<2*d;++t) {
    s[t]=v[ids[init]];
    if(t+1===2*d) break;
    for(let i=0;i<D;++i) {
      let total=0;
      for(let j=off[i];j<off[i+1];++j) total+=v[to[j]];
      w[i]=total%65521;
    }
    [v,w]=[w,v];
  }
  console.log(JSON.stringify({k,states:D,terms:s.length,
    termsHash:crypto.createHash('sha256').update(s.join(',')).digest('hex')}));
}
for(const arg of process.argv.slice(2)) run(Number(arg));
