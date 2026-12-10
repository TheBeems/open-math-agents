import assert from "node:assert/strict";
import {writeFileSync} from "node:fs";

// Faber, arXiv:2509.13432v2, Definition 2.3 and Sections 6.2–6.3.
// A permutation is its list of images. mul(a,b) applies b before a.
const range = n => Array.from({length: n}, (_, i) => i);
const mul = (a,b) => b.map(x => a[x]);
const key = p => p.join(",");
function inverse(p) {
  const q = new Array(p.length);
  p.forEach((v,i) => { q[v] = i; });
  return q;
}
function cycles(p) {
  const seen = new Set();
  const answer = [];
  for (const i of range(p.length)) {
    if (seen.has(i)) continue;
    const c = [];
    let j = i;
    while (!seen.has(j)) {
      c.push(j); seen.add(j); j = p[j];
    }
    assert.equal(j, i);
    answer.push(c);
  }
  return answer;
}
const cycleType = p => cycles(p).map(c => c.length).sort((a,b) => a-b).join(",");
function evenPermutations(xs) {
  const results = [];
  function descend(prefix, rest, parity) {
    if (!rest.length) { if (!parity) results.push(prefix); return; }
    for (const [j,x] of rest.entries()) {
      descend([...prefix,x], rest.filter(y => x !== y), parity ^ (j % 2));
    }
  }
  descend([],xs,0);
  return results;
}
const G = evenPermutations(range(5));
const s = [1,2,3,4,0];
assert.equal(G.length,60);

function cosetGraph(h) {
  const rep = g => [key(g),key(mul(g,h))].sort()[0];
  const reps = G.filter(g => key(g) === rep(g));
  const index = new Map(reps.map((g,i) => [key(g),i]));
  const coset = g => index.get(rep(g));
  const edges = reps.map(() => new Set());
  for (const g of G) {
    for (const t of [s,mul(h,s)]) edges[coset(g)].add(coset(mul(g,t)));
  }
  assert.equal(reps.length,30);
  const out = edges.map((e,i) => {
    assert.equal(e.size,2);
    assert(!e.has(i));
    return [...e].sort((a,b) => a-b);
  });
  const inc = reps.map(() => []);
  for (const [i,row] of out.entries()) for (const j of row) inc[j].push(i);
  assert(inc.every(row => row.length === 2));
  const autos = G.map(a => reps.map(g => coset(mul(a,g))));
  return {out,inc,autos};
}
function alternating({out,inc}) {
  const first = new Array(out.length);
  const second = new Array(out.length);
  const blocks = [];
  for (const root of range(out.length)) {
    if (first[root] !== undefined) continue;
    const block = [];
    let v = root, w = out[root][0];
    do {
      assert.equal(first[v],undefined);
      first[v]=w; second[v]=out[v].find(z=>z!==w); block.push(v);
      v=inc[w].find(z=>z!==v);
      w=out[v].find(z=>z!==w);
    } while (v!==root);
    blocks.push(block);
  }
  assert.equal(new Set(first).size,out.length);
  assert.equal(new Set(second).size,out.length);
  return {first,second,blocks};
}
function fromMask(mask,{first,second,blocks}) {
  const f=first.slice(),g=second.slice();
  for (const [i,block] of blocks.entries()) {
    if (mask & (1<<i)) for (const v of block) [f[v],g[v]]=[g[v],f[v]];
  }
  return [f,g];
}
function toMask(p,{first,second,blocks}) {
  let mask=0;
  for (const [i,block] of blocks.entries()) {
    const swapped=p[block[0]]===second[block[0]];
    const selected=swapped ? second : first;
    assert(block.every(x=>p[x]===selected[x]));
    if (swapped) mask|=1<<i;
  }
  return mask;
}
const addCount=(counts,k)=>{ counts[k]=(counts[k]??0)+1; };
function gcd(a,b) {while (b) [a,b]=[b,a%b]; return a;}
const lcm=(a,b)=>a/gcd(a,b)*b;
function transpositionPower(p) {
  const c=cycles(p);
  const even=c.filter(x => x.length%2===0);
  if (even.length!==1 || even[0].length!==2) return undefined;
  const exponent=c.filter(x=>x.length%2).reduce((t,x)=>lcm(t,x.length),1);
  return {points:even[0],exponent};
}
function orbitGraph(p,q,[a,b]) {
  const edges=[[a,b]], seen=new Set([key([Math.min(a,b),Math.max(a,b)])]);
  const adj=p.map(()=>new Set());
  for (const [x,y] of edges) {
    adj[x].add(y);adj[y].add(x);
    for(const f of [p,q]) {
      const pair=[f[x],f[y]].sort((u,v)=>u-v);
      if(!seen.has(key(pair))) {seen.add(key(pair));edges.push(pair);}
    }
  }
  const component=new Set([a]);
  for (const v of component) for (const w of adj[v]) component.add(w);
  return {pairOrbit:edges.length,connectedVertices:component.size,block:[...component].sort((a,b)=>a-b)};
}
function groupCertificate(a,b) {
  // A connected graph of transpositions generates the entire symmetric group.
  // Search for a positive word whose suitable power moves exactly two points.
  let words=[{word:"",p:range(a.length)}];
  for(let n=1;n<=10;n++) {
    const next=[];
    for(const {word,p} of words) for(const [letter,gen] of [["A",a],["B",b]]) {
      const q=mul(p,gen), w=word+letter;
      next.push({word:w,p:q});
      const t=transpositionPower(q);
      if(!t) continue;
      const orbit=orbitGraph(a,b,t.points);
      if(orbit.connectedVertices===a.length)
        return {word:w,...t,...orbit,wordCycleType:cycleType(q)};
    }
    words=next;
  }
}

// Deterministic Schreier--Sims. Every Schreier generator for each successive
// point stabilizer must sift to the identity before we report an order.
function stabilizerChain(generators,trace) {
  const degree=generators[0].length, id=range(degree);
  const product=trace ? (a,b)=>trace.product(a,b) : mul;
  const invert=trace ? a=>trace.invert(a) : inverse;
  const strong=id.map(()=>[]);
  const firstMoved=p=>p.findIndex((v,i)=>v!==i);
  for(const g of generators) {
    const level=firstMoved(g);
    if(level>=0) strong[level].push(g);
  }
  while(true) {
    const levels=id.map(i=>{
      const gens=strong.slice(i).flat();
      const tr=new Map([[i,id]]), invTr=new Map([[i,id]]);
      for(const [x,tx] of tr) for(const g of gens) {
        const y=g[x];
        if(!tr.has(y)) {const t=product(g,tx);tr.set(y,t);invTr.set(y,invert(t));}
      }
      return {tr,invTr,gens};
    });
    function sift(p,start=0) {
      for(let j=start;j<degree;j++) {
        if(p[j]===j) continue;
        const t=levels[j].invTr.get(p[j]);
        if(!t) return {level:j,residue:p};
        p=product(t,p);
      }
      return {level:-1,residue:p};
    }
    let added=false;
    outer: for(const [i,{tr,invTr,gens}] of levels.entries()) for(const [x,tx] of tr) for(const g of gens) {
      const s=product(invTr.get(g[x]),product(g,tx));
      const {level,residue}=sift(s,i+1);
      if(level>=0) {strong[level].push(residue); added=true; break outer;}
    }
    if(added) continue;
    const indices=levels.map(l=>l.tr.size);
    return {indices,order:indices.reduce((s,n)=>s*BigInt(n),1n),contains:p=>{
      if(trace) return reconstruct(p).member;
      return sift(p).level<0;
    },levels,strong,reconstruct};
    function reconstruct(target) {
      let residue=target;
      const factors=[];
      for (let i=0;i<degree;i++) {
        if(residue[i]===i) continue;
        const t=levels[i].tr.get(residue[i]);
        if(!t) return {member:false};
        factors.push(t);
        residue=mul(levels[i].invTr.get(residue[i]),residue);
      }
      const reconstructed=factors.reduce(product,id);
      assert.deepEqual(reconstructed,target);
      return {member:true,reconstructed};
    }
  }
}

// Store at most one node per group element. Sifting an external target uses
// only plain permutations until all factors have been found in the transversals.
function slpRecorder(a,b) {
  const all=[], index=new Map();
  function remember(op,table,args=[]) {
    const k=key(table);
    if(!index.has(k)) {index.set(k,all.length);all.push({op,args,table});}
    return table;
  }
  function node(p) {const i=index.get(key(p));assert(i!==undefined);return i;}
  remember("id",range(a.length));remember("A",a);remember("B",b);
  return {all,node,
    product:(x,y)=>remember("mul",mul(x,y),[node(x),node(y)]),
    invert:x=>remember("inv",inverse(x),[node(x)])};
}

function blockSystem(a,b,block) {
  const blocks=[block], lookup=new Set([key(block)]);
  for(const x of blocks) for(const g of [a,b]) {
    const image=x.map(v=>g[v]).sort((i,j)=>i-j);
    if(!lookup.has(key(image))) {lookup.add(key(image));blocks.push(image);}
  }
  assert.equal(blocks.length*block.length,a.length);
  assert.equal(new Set(blocks.flat()).size,a.length);
  const label=new Map(blocks.flatMap((xs,i)=>xs.map(x=>[x,i])));
  const top=g=>blocks.map(xs=>label.get(g[xs[0]]));
  return {blocks,top:[top(a),top(b)]};
}

// Compute the full directed graph stabilizer of 0 by simultaneous color
// refinement, then branch on each possible image in a nonsingleton cell.
function fullAutomorphisms({out,inc,autos}) {
  const n=out.length, id=range(n), fix=[];
  const histogram=xs=>[...xs].sort((a,b)=>a-b).join(",");
  function search(left,right) {
    while(true) {
      const signature=(c,i)=>[c[i],histogram(out[i].map(j=>c[j])),histogram(inc[i].map(j=>c[j]))].join("|");
      const ids=new Map();
      const number=k=>{if(!ids.has(k)) ids.set(k,ids.size);return ids.get(k);};
      const l=id.map(i=>number(signature(left,i))),r=id.map(i=>number(signature(right,i)));
      if(histogram(l)!==histogram(r)) return;
      const stable=ids.size===new Set(left).size;
      left=l;right=r;
      if(stable) break;
    }
    const cells=[...new Set(left)].map(c=>id.filter(i=>left[i]===c));
    const chosen=cells.filter(s=>s.length>1).sort((a,b)=>a.length-b.length)[0];
    if(!chosen) {
      const p=left.map(c=>right.indexOf(c));
      assert(id.every(i=>out[i].every(j=>out[p[i]].includes(p[j]))));
      fix.push(p);return;
    }
    const v=chosen[0],fresh=cells.length;
    for (const w of id.filter(i=>right[i]===left[v])) {
      const l=left.slice(), r=right.slice();l[v]=r[w]=fresh;search(l,r);
    }
  }
  const c=id.map(i=>Number(i===0));
  search(c,c);
  const transport=new Map(autos.map(g=>[g[0],g]));
  assert.equal(transport.size,n);
  return [...transport.values()].flatMap(g=>fix.map(f=>mul(g,f)));
}

// Extend the prescribed rows in a full cyclic wreath product. Perfect
// matchings exhaust the regular bipartite graph of remaining block capacities.
function sharpWreath(a,b,autos,chain,blockSize) {
  const powerCycle=autos.find(z=>cycles(z).every(c=>c.length===blockSize) &&
    key(mul(z,a))===key(mul(a,z)) && key(mul(z,b))===key(mul(b,z)));
  if(!powerCycle) return undefined;
  const blocks=cycles(powerCycle),d=blocks.length,k=blockSize;
  const factorial=n=>n<=1 ? 1n : BigInt(n)*factorial(n-1);
  if(BigInt(k)**BigInt(d)*factorial(d)!==chain.order) return undefined;
  const coord=[];
  for(const [i,xs] of blocks.entries()) for(const [j,x] of xs.entries()) coord[x]=[i,j];
  const rows=[range(a.length),a,b];
  const slots=range(d).map(()=>range(d).map(()=>new Set(range(k))));
  for(const g of rows) for(const [i,xs] of blocks.entries()) {
    const [j,phase]=coord[g[xs[0]]];
    assert(xs.every((x,t)=>g[x]===blocks[j][(t+phase)%k]));
    assert(slots[i][j].delete(phase));
  }
  function perfectMatching(i,used,partial) {
    if(i===d) return partial;
    for(const j of range(d)) if(!used.includes(j) && slots[i][j].size) {
      const matching=perfectMatching(i+1,[...used,j],[...partial,j]);
      if(matching) return matching;
    }
  }
  while(rows.length<a.length) {
    const p=[],match=perfectMatching(0,[],[]);assert(match);
    for(const [i,j] of match.entries()) {
      const phase=slots[i][j].values().next().value;
      assert(slots[i][j].delete(phase));
      blocks[i].forEach((x,t)=>{p[x]=blocks[j][(t+phase)%k];});
    }
    rows.push(p);
  }
  assert(rows.every(p=>new Set(p).size===a.length && chain.contains(p)));
  assert(range(a.length).every(x=>new Set(rows.map(p=>p[x])).size===a.length));
  // Each row is recovered from the images of one marked point per z-cycle.
  return {z:powerCycle,roots:blocks.map(c=>c[0]),images:rows.map(p=>blocks.map(c=>p[c[0]])),
    verifiedOrderedVertexPairs:a.length**2};
}
function report(name,h) {
  const graph=cosetGraph(h), data=alternating(graph);
  const count=1<<data.blocks.length, full=count-1;
  const seen=new Set(), typeCounts={}, classCounts={}, blockWitnesses=[];
  const fullSeen=new Set(),fullClassCounts={},fullAutos=fullAutomorphisms(graph);
  const sortedBlocks=xs=>xs.map(ys=>key([...ys].sort((a,b)=>a-b))).sort().join(";");
  const sourceTargetAligned=sortedBlocks(data.blocks)===sortedBlocks(data.blocks.map(xs=>xs.map(x=>data.first[x])));
  let certificate;
  for(let mask=0;mask<count/2;mask++) {
    const [a,b]=fromMask(mask,data);
    const type=[cycleType(a),cycleType(b)].sort().join(" | ");
    addCount(typeCounts,type);
    if(!seen.has(mask)) {
      addCount(classCounts,type);
      const blocks=[];
      for (let j=1;j<a.length;j++) {
        const result=orbitGraph(a,b,[0,j]);
        if(result.connectedVertices!==a.length && !blocks.some(x=>key(x)===key(result.block))) blocks.push(result.block);
      }
      const entry={mask,type,blocks};
      if(name==="6.3") {
        const chain=stabilizerChain([a,b]);
        entry.order=String(chain.order);
        entry.indices=chain.indices.filter(x=>x>1);
        const system=blockSystem(a,b,blocks[0]);
        const topChain=stabilizerChain(system.top);
        entry.system=system;
        entry.topOrder=String(topChain.order);
        entry.kernelOrder=String(chain.order/topChain.order);
        entry.sharp=sharpWreath(a,b,graph.autos,chain,blocks[0].length);
      }
      blockWitnesses.push(entry);
      for(const perm of graph.autos) {
        const image=toMask(mul(mul(perm,a),inverse(perm)),data);
        seen.add(Math.min(image,full^image));
      }
    }
    if(!fullSeen.has(mask)) {
      addCount(fullClassCounts,type);
      for(const perm of fullAutos) {
        const image=toMask(mul(mul(perm,a),inverse(perm)),data);
        fullSeen.add(Math.min(image,full^image));
      }
    }
    if(!certificate) {
      const result=groupCertificate(a,b);
      if(result) certificate={mask,A:a,B:b,...result};
    }
  }
  assert.equal(seen.size,count/2);
  assert.equal(fullSeen.size,count/2);
  return {example:name, sizes:data.blocks.map(b=>b.length),ordered:count,unordered:count/2,sourceTargetAligned,
    fullAutOrder:fullAutos.length,fullClasses:fullClassCounts,
    typeCounts, classesByType:classCounts,totalClasses:Object.values(classCounts).reduce((a,b)=>a+b,0),
    blockWitnesses,certificate:certificate??null};
}
function makeSlp63() {
  const h=[1,0,3,2,4], graph=cosetGraph(h), data=alternating(graph);
  const [a,b]=fromMask(1,data),trace=slpRecorder(a,b);
  const chain=stabilizerChain([a,b],trace),chainEnd=trace.all.length;
  const sharp=sharpWreath(a,b,graph.autos,chain,5);
  const zCycles=cycles(sharp.z);
  const originalRows=sharp.images.map(images=>{
    const row=new Array(30);
    for (const [i,c] of zCycles.entries()) {
      let y=images[i];
      for (const x of c) {row[x]=y;y=sharp.z[y];}
    }
    return row;
  });
  const originalRowNodes=originalRows.map(p=>trace.node(chain.reconstruct(p).reconstructed));
  const originalStrong=chain.strong.map(xs=>xs.map(trace.node));
  const included=new Set();
  function keep(i) {
    if(included.has(i)) return;
    included.add(i);
    for(const j of trace.all[i].args) keep(j);
  }
  originalStrong.flat().forEach(keep);
  originalRowNodes.forEach(keep);
  const ids=[...included].sort((a,b)=>a-b), remap=new Map(ids.map((old,i)=>[old,i]));
  const nodes=ids.map(old=>{
    const {op,args,table}=trace.all[old];
    return {op,args:args.map(i=>remap.get(i)),table};
  });
  const cert={
    schema:"faber-a5-straight-line-permutations-v1",
    source:"https://arxiv.org/html/2509.13432v2#S6.SS3",
    convention:"All indices are zero-based. p[x] is the image of x. mul(l,r)[x] = l[r[x]]. inv is the inverse permutation. Each node uses only earlier node indices. The first three sharpRows are id,A,B in that order.",
    graph:{s,h,vertexRepresentatives:G.filter(g=>key(g)<=key(mul(g,h))),mask:1,
      edges:"For every g in A5, the two edges from gH lead to gsH and ghsH; representatives are the lexicographically least permutations in each coset, sorted lexicographically.",
      matchingConstruction:"In each alternating component start at the least source, choose its smaller target for the base first matching, and follow the bipartite cycle. Mask 1 interchanges the two matchings on the first component.",
      sourceBlocks:data.blocks},
    schreierSims:{base:range(30),orbitSizes:chain.indices,order:String(chain.order),
      strongGeneratorNodesByFirstMovedPoint:originalStrong.map(xs=>xs.map(i=>remap.get(i))),
      retainedChainNodes:ids.filter(i=>i<chainEnd).length,
      description:"The retained prefix contains only chain-computation nodes needed by the listed strong generators or final rows. The suffix contains only nodes used to reconstruct required rows from the transversals."},
    nodes,sharpRows:originalRowNodes.map(i=>remap.get(i))};
  const verified=[];
  for (const [i,node] of cert.nodes.entries()) {
    assert(node.args.every(j=>Number.isInteger(j)&&j>=0&&j<i));
    const p=node.op==="id"?range(30):node.op==="A"?a:node.op==="B"?b:
      node.op==="inv"?inverse(verified[node.args[0]]):mul(verified[node.args[0]],verified[node.args[1]]);
    assert.deepEqual(p,node.table);verified.push(p);
  }
  assert.equal(new Set(verified.map(key)).size,verified.length);
  const rows=cert.sharpRows.map(i=>verified[i]);
  assert.deepEqual(rows.slice(0,3),[range(30),a,b]);
  assert.deepEqual(rows,originalRows);
  assert(range(30).every(v=>new Set(rows.map(p=>p[v])).size===30));
  return cert;
}
if (process.argv.includes("--write-slp")) {
  const cert=makeSlp63();
  const fields=Object.entries(cert).map(([k,v])=>k==="nodes"?
    '  "nodes": [\n'+v.map(node=>'    '+JSON.stringify(node)).join(',\n')+'\n  ]':
    '  '+JSON.stringify(k)+': '+JSON.stringify(v));
  const body='{\n'+fields.join(',\n')+'\n}\n';
  writeFileSync(new URL("a5-63-slp.json",import.meta.url),body);
  console.log(JSON.stringify({nodes:cert.nodes.length,rows:cert.sharpRows.length,
    prefix:cert.schreierSims.retainedChainNodes,bytes:Buffer.byteLength(body)}));
} else {
  for(const [name,h] of [["6.2",[2,3,0,1,4]],["6.3",[1,0,3,2,4]]]) {
    console.log(JSON.stringify(report(name,h),null,2));
  }
}
