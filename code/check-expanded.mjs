// Run with Node.js, no packages. The only input is expanded.json.
import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const data=JSON.parse(readFileSync(new URL('expanded.json',import.meta.url)));
const range=n=>Array.from({length:n},(_,i)=>i);
function wt(x){
 x=x-((x>>>1)&0x55555555);
 x=(x&0x33333333)+((x>>>2)&0x33333333);
 return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;
}
const goals=[20,26,16,19,21,23];
assert.deepEqual(data.map(x=>x.b),[20,24,28,32,36,40]);
for(const [idx,{b,basis,proofs}] of data.entries()){
 const m=b/2,t=2**m,all=t*t-1;
 const goal=goals[idx];
 function valid(x){assert(Number.isSafeInteger(x)&&x>=0&&x<=all)}
 const negate=x=>all-x;
 const dot=(x,y)=>b-2*(wt((x%t)^(y%t))+wt(Math.floor(x/t)^Math.floor(y/t)));
 const gram=rows=>{
  rows.forEach(valid);
  for(let i=0;i<rows.length;i++)for(let j=0;j<=i;j++)
   assert.equal(dot(rows[i],rows[j]),i===j?b:0);
 };
 gram(basis);assert.equal(basis.length,b);
 // A possible sign column is balanced on each half, as the common
 // rows include the all-ones and the half-and-half rows. Fix its last
 // sign positive. Match low and high masks by half distances. Any hash
 // collisions are retained and resolved by the full dot product test.
 const halves=[];
 for(let x=0;x<t;x++)if(wt(x)===m/2)halves.push(x);
 const cache=new Map();
 function pool(P){
  const tag=P.join(',');
  if(cache.has(tag))return cache.get(tag);
  gram(P);assert.equal(P[0],0);assert.equal(P[1],t-1);
  const L=P.map(x=>x%t),H=P.map(x=>Math.floor(x/t));
  const left=new Map(),out=[];
  for(const x of halves){
   let z=0;
   for(let j=2;j<P.length;j++)z=(Math.imul(z,m+1)+wt(x^L[j]))|0;
   if(!left.has(z))left.set(z,[]);
   left.get(z).push(x);
  }
  for(const y of halves)if(y<t/2){
   let z=0;
   for(let j=2;j<P.length;j++)z=(Math.imul(z,m+1)+m-wt(y^H[j]))|0;
   for(const x of left.get(z)??[]){
    const v=x+t*y;
    if(P.every(a=>!dot(v,a)))out.push(v);
   }
  }
  assert(out.length>0);
  cache.set(tag,out);return out;
 }
 for(const {kind,d,e,rows} of proofs){
  const P=rows[0],p=pool(P);
  if(kind==='solo'||kind==='pair'){
   const [,A,B,M]=rows;
   gram(P.concat(A));assert.equal(b-P.length-A.length,d);
   if(kind==='solo'){
    assert.equal(e,0);
    for(const x of p)assert(A.some(a=>dot(a,x)!==0));
   }else{
    gram(P.concat(B));assert.equal(b-P.length-B.length,e);
    assert.equal(M.length,A.length*B.length);
    assert(M.every(v=>Number.isInteger(v)&&Math.abs(v)<=1000000));
    // At most 40^2 terms of magnitude <= 40^2 * 10^6, below 2^53.
    for(const x of p){
     let sum=0,k=0;
     for(const a of A)for(const z of B)sum+=dot(a,x)*M[k++]*dot(z,x);
     assert(sum>0);
    }
   }
  } else {
   assert(kind==='double'||kind==='extra');
   const pairs=rows.at(-1);assert(pairs.length%2===0);
   pairs.forEach(valid);
   const C=range(pairs.length/2).map(i=>pairs.slice(i*2,i*2+2));
   assert.equal(d,2*b-2*P.length-C.length);
   for(const [x,y] of C)assert(P.every(r=>dot(r,x)===0&&dot(r,y)===0));
   for(let i=0;i<C.length;i++)for(let j=0;j<i;j++)
    assert.equal(dot(C[i][0],C[j][0])+dot(C[i][1],C[j][1]),0);
   const both=p.concat(p.map(negate));
   // A global sign fixes the last sign in the first half.
   for(const x of p)for(const y of both)
    assert(C.some(([a,z])=>dot(a,x)+dot(z,y)!==0));
   if(kind==='extra'){
    const A=rows[1];gram(P.concat(A));assert.equal(e,b-P.length-A.length);
    const imgs=both.map(x=>A.map(a=>dot(a,x)).join(','));
    assert.equal(new Set(imgs).size,both.length);
   } else assert.equal(e,0);
  }
 }
 function coverage(h){
  const S=new Set([0]);
  for(const {kind,d,e} of proofs){
   if(kind==='solo'||kind==='pair'){
    for(let i=0;i<=h;i++)for(let j=0;j<=h-i;j++)S.add(d*i+e*j);
   }else for(let j=0;j<=h-2;j++)S.add(d+j*e);
  }
  return S;
 }
 for(const h of b<=24?[2]:[1,2,4,5,6,7]){
   const S=coverage(h);
   for(let d=8;d<=(b<=24?goal:h*goal);d++)
    if(d===8||d===12||d>=14)assert(S.has(d),'uncovered '+[b,h,d]);
 }
 if(b>=28){
   for(let j=14;j<goal;j++)assert(proofs.some(v=>v.kind==='pair'&&v.d===j&&v.e===j+1));
   assert(7*goal+1>=14*8);
 }
 console.log('Width',b,'passed',proofs.length,'records and coverage up to',goal+(b<=24?'':'h'));
}
