// Faber 6.2 and 6.3, using the cosets and edge relation in Definition 2.3.
import assert from 'node:assert/strict';
import {writeFileSync} from 'node:fs';
const identity=n=>Array.from({length:n},(_,i)=>i);
const compose=(a,b)=>b.map(i=>a[i]);
const inverse=a=>{const b=[];a.forEach((v,i)=>b[v]=i);return b};
const key=a=>a.join(',');
function cycles(a){const seen=new Set(),out=[];for(let i=0;i<a.length;i++){if(seen.has(i))continue;const row=[];for(let j=i;!seen.has(j);j=a[j]){seen.add(j);row.push(j)}out.push(row)}return out}
const gcd=(a,b)=>b?gcd(b,a%b):a;
function group(gens){const id=identity(gens[0].length),seen=new Set([key(id)]),out=[id];for(const g of out)for(const h of gens){const f=compose(g,h);if(!seen.has(key(f))){out.push(f);seen.add(key(f))}}return out}
function cosetGraph(h){
  const s=[1,2,3,4,0],gs=group([h,s]).sort((a,b)=>key(a).localeCompare(key(b)));
  assert.equal(gs.length,60);
  const quotient=g=>[key(g),key(compose(g,h))].sort()[0];
  const reps=gs.filter(g=>quotient(g)===key(g)), idx=new Map(reps.map((g,i)=>[key(g),i]));
  const adj=reps.map(g=>[g,compose(g,h)].map(x=>idx.get(quotient(compose(x,s)))).sort((a,b)=>a-b));
  assert(adj.every(([a,b],i)=>a!==b&&a!==i&&b!==i));
  return {adj,reps}
}
function factors(adj){
  const n=adj.length, left=identity(n).map(()=>[]);for(let x=0;x<n;x++)for(const y of adj[x])left[y].push(x);
  assert(left.every(xs=>xs.length===2));
  const A=Array(n),C=Array(n),comps=[];for(let start=0;start<n;start++){
    if(A[start]!==undefined)continue;let x=start,dest=adj[x][0];const xs=[];do{
      xs.push(x);A[x]=dest;C[x]=adj[x].find(z=>z!==dest);
      const z=left[dest].find(z=>z!==x);x=z;dest=adj[x].find(z=>z!==dest);
    }while(x!==start);comps.push(xs)
  }
  assert.equal(new Set(A).size,n);assert.equal(new Set(C).size,n);
  return {A,C,comps}
}
function powers(n){const cache=new Map();return (a,k)=>{const s=key(a)+'^'+k;if(!cache.has(s)){let x=identity(n),b=a;for(let t=k;t;t=Math.floor(t/2),b=compose(b,b))if(t%2)x=compose(b,x);cache.set(s,x)}return cache.get(s)}}
function findGenerators(a,b,maxDepth){
  const pa=powers(30), cs=[],ts=[];let layer=[{map:identity(30),w:''}];
  for(let d=1;d<=maxDepth;d++){
    const next=[];for(const {map,w} of layer)for(const [ch,g] of [['0',a],['1',b]]){
      const f=compose(g,map),word=w+ch,cy=cycles(f),len=cy.map(x=>x.length);
      if(len.length===1)cs.push({word,order:cy[0]});
      if(len.filter(x=>x%2===0).length===1 && len.includes(2)){
        const power=len.filter(x=>x%2).reduce((a,b)=>a*b/gcd(a,b),1),tr=pa(f,power);
        const moved=identity(30).filter(i=>tr[i]!==i);assert.equal(moved.length,2);
        ts.push({word,power,moved})
      }
      next.push({map:f,w:word})
    }
    for(const c of cs)for(const t of ts){
      const gap=Math.abs(c.order.indexOf(t.moved[0])-c.order.indexOf(t.moved[1]));
      if(gcd(gap,30)===1)return {cycle:c.word,transposition:t.word,exponent:t.power,swapped:t.moved,distance:gap};
    }
    layer=next
  }
  return null
}
const findings=[];for(const [example,h] of [['6.2',[2,3,0,1,4]],['6.3',[1,0,3,2,4]]]){
  const {adj,reps}=cosetGraph(h),{A,C,comps}=factors(adj);
  const types={},items=[];for(let mask=0;mask<2**(comps.length-1);mask++){
    const a=A.slice(),b=C.slice();comps.forEach((xs,i)=>{if((mask>>i)&1)for(const x of xs)[a[x],b[x]]=[b[x],a[x]]});
    for(const f of [a,b]){const k=cycles(f).map(c=>c.length).sort((a,b)=>a-b).join(',');types[k]=(types[k]||0)+1}
    items.push({mask,a,b})
  }
  let certificate;
  const preferred=items.filter(({a,b})=>cycles(a).length>1&&cycles(b).length>1);
  outer:for(const depth of [6,9,12])for(const {mask,a,b} of [...preferred,...items]){
    const data=findGenerators(a,b,depth);if(data){certificate={mask,a,b,...data};break outer}
  }
  findings.push({example,h,components:comps.map(c=>c.length),types,cosets:reps,adj,certificate});
  console.log(JSON.stringify({example,components:comps.map(c=>c.length),types,certificate}));
}
writeFileSync(new URL('./a5-factor-witnesses.json',import.meta.url),JSON.stringify(findings,null,2)+'\n');
