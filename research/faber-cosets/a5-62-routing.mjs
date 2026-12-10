import assert from 'node:assert/strict';
import {readFileSync,writeFileSync} from 'node:fs';
const dir=new URL('.',import.meta.url);
const [{adj,certificate:cert}]=JSON.parse(readFileSync(new URL('a5-factor-witnesses.json',dir)));
const {a,b}=cert,n=a.length,vertices=Array.from({length:n},(_,i)=>i);
const compose=(p,q)=>q.map(x=>p[x]);
function power(p,k){let q=vertices;for(let i=0;i<k;i++)q=compose(p,q);return q}
const evaluate=w=>[...w].reduce((q,c)=>compose([a,b][Number(c)],q),vertices);
const c=evaluate(cert.cycle),t=power(evaluate(cert.transposition),cert.exponent);
const moved=vertices.filter(i=>i!==t[i]);assert.equal(moved.length,2);
assert(vertices.every(x=>a[x]!==x&&b[x]!==x&&a[x]!==b[x]&&adj[x].includes(a[x])&&adj[x].includes(b[x])));
const [v0,v1]=moved,step=vertices.find(k=>power(c,k)[v0]===v1);
const path=vertices.map(i=>power(c,(i*step)%n)[v0]);assert.equal(new Set(path).size,n);
const conj=vertices.map(i=>compose(power(c,i),compose(t,power(c,(n-i)%n))));
const rows=[vertices,a,b],used=vertices.map(x=>new Set(rows.map(row=>row[x])));
while(rows.length<n){
  const inv=Array(n).fill(-1);
  function augment(x,visited){
    for(const y of vertices){
      if(visited[y]||used[x].has(y))continue;
      visited[y]=true;
      if(inv[y]===-1||augment(inv[y],visited)){inv[y]=x;return true}
    }
    return false
  }
  for(const x of vertices)assert(augment(x,Array(n).fill(false)));
  const p=Array(n);for(const y of vertices)p[inv[y]]=y;
  rows.push(p);for(const x of vertices)used[x].add(p[x]);
}
function express(p){
  const q=vertices.slice(),factors=[];
  for(let i=0;i<n;i++){
    let j=path.findIndex(x=>q[x]===p[path[i]]);assert(j>=i);
    while(j>i){
      const k=(j-1)*step%n,x=path[j-1],y=path[j];assert.equal(conj[k][x],y);
      [q[x],q[y]]=[q[y],q[x]];factors.push(k);j--
    }
  }
  assert.deepEqual(q,p);
  factors.reverse();assert.deepEqual(factors.reduce((z,k)=>compose(conj[k],z),vertices),p);
  return factors
}
const schedules=rows.slice(3).map(express);
function wordFor(i){return cert.cycle.repeat((n-i)%n)+cert.transposition.repeat(cert.exponent)+cert.cycle.repeat(i)}
// Each list consists only of positive letters; include the literal required three words.
const words=['','0','1',...schedules.map(s=>[...s.map(wordFor).join('')].reverse().join(''))];
// The registered endpoint is foldr: the rightmost matching acts first.
for(const [i,w] of words.entries())assert.deepEqual([...w].reduceRight((q,ch)=>compose([a,b][Number(ch)],q),vertices),rows[i]);
assert.equal(new Set(words).size,n);assert(vertices.every(x=>new Set(rows.map(p=>p[x])).size===n));
const report={example:'6.2',factorMask:cert.mask,cycleWord:cert.cycle,swapWord:cert.transposition,swapExponent:cert.exponent,cycleLength:n,conjugateConvention:'Build the forward sequence C^(30-i mod 30) T C^i for each listed i. T is swapWord repeated swapExponent times. Concatenate, then reverse all letters to obtain the LTS foldr word.',rows,schedules,wordLengths:words.map(w=>w.length)};
writeFileSync(new URL('a5-62-routing.json',dir),JSON.stringify(report)+'\n');
console.log(JSON.stringify({orders:[a,b].map(p=>{let k=1;while(!power(p,k).every((x,i)=>x===i))k++;return k}),rows:rows.length,distinctDestinations:vertices.map(x=>new Set(rows.map(p=>p[x])).size),shortest:Math.min(...report.wordLengths.slice(3)),longest:Math.max(...report.wordLengths),factorWordCount:schedules.reduce((s,x)=>s+x.length,0)}));
