// Exact linear feasibility for the saturated 13-three-hit profile.
// Integer coefficients only; every primitive arithmetic result must be safe.
const A=[[0,0,0],[1,0,0],[1,1,0],[1,1,1]], zero=[0,0,0];
const safe=n=>{if(!Number.isSafeInteger(n))throw new Error('integer overflow');return n;};
const mul=(x,c)=>x.map(a=>safe(a*c)), add=(x,y)=>x.map((a,j)=>safe(a+y[j])), sub=(x,y)=>add(x,mul(y,-1)), nz=x=>x.some(Boolean);
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const norm=x=>{const g=x.reduce(gcd,0);return g?x.map(a=>a/g):x;};
const uniq=xs=>[...new Map(xs.map(x=>{x=norm(x);return [x.join(),x]})).values()];
function basis(xs){const out=[];for(let x of xs){x=norm(x);for(const [j,y] of out)x=norm(sub(mul(x,y[j]),mul(y,x[j])));const j=x.findIndex(Boolean);if(j!==-1)out.push([j,x[j]>0?x:mul(x,-1)]);}return out;}
function reduce(x,bs){for(const [j,y] of bs)x=norm(sub(mul(x,y[j]),mul(y,x[j])));return x;}
function feasible(xs){for(let j=0;j<3;j++){xs=uniq(xs);if(xs.some(x=>!nz(x)))return false;const p=xs.filter(x=>x[j]>0),n=xs.filter(x=>x[j]<0),z=xs.filter(x=>!x[j]);xs=z.concat(p.flatMap(x=>n.map(y=>add(mul(x,-y[j]),mul(y,x[j])))));}return !xs.length;}
const useCut=!process.argv.includes('--omit-separation');
let single=0,pairs=0,livePairs=0,example=null;const gaps=[[1,0,0],[0,1,0],[0,0,1]];
const diffs=A.flatMap((a,i)=>A.slice(0,i).map(b=>sub(a,b)));
const sid=diffs.flatMap((d,i)=>diffs.slice(0,i).map(e=>sub(d,e)));
const test=(eq,strict,avoid)=>{const bs=basis(eq);return avoid.every(x=>nz(reduce(x,bs)))&&feasible(strict.map(x=>reduce(x,bs)));};
for(let k=0;k<4;k++){
 const S=A.flatMap((a,i)=>A.slice(0,i).map(b=>add(a,b))).concat([mul(A[k],2)]), cand=[];
 const D=A.flatMap((a,i)=>A.filter((_,j)=>i!==j||i===k).map(b=>sub(b,a)));
 for(const u of S)for(const v of S)if(u!==v)for(const a of A)for(const b of A){
  const d=sub(b,a), gap=sub(v,u), t=sub(mul(gap,3),mul(d,2)); // t=2*T
  const eq=sub(add(u,v),mul(add(a,b),2));
  const cut=S.flatMap(z=>[sub(add(t,mul(z,2)),mul(A[3],4)),sub(t,mul(z,2))]);
  // The four-hit step is gap/2; each three-hit step is (t+2*e)/4.
  const avoid=D.map(e=>sub(mul(gap,2),add(t,mul(e,2))));
  if(test([eq],gaps.concat([gap],useCut?cut:[]),sid.concat(avoid)))cand.push({gap,t,eq,cut,avoid});
 }
 single+=cand.length;
 for(let i=0;i<cand.length;i++)for(const x of cand.slice(0,i)){
   const y=cand[i];pairs++;
   if(test([x.eq,y.eq,sub(x.t,y.t)],gaps.concat([x.gap,y.gap],useCut?x.cut.concat(y.cut):[]),sid.concat(x.avoid,y.avoid,[sub(x.gap,y.gap)]))){livePairs++;example??={k,x,y};}
 }
}
if(useCut&&!(single===34&&pairs===140&&livePairs===0))throw new Error('unexpected surviving pair or changed enumeration');
if(!useCut&&livePairs!==16)throw new Error('negative control changed');
console.log({useCut,single,pairs,livePairs});
// Sharpness control: 13 distinct three-hit steps and one compatible four-hit row.
const L=[0,2,6,14], T=32, M=new Set(), steps=new Set();
for(const a of L)for(const b of L)if(a!==b||a===0){M.add((T+a+b)/2);steps.add((T+b-a)/2);}
if(M.size!==7||steps.size!==13||steps.has(6)||!M.has(20)||!M.has(26))throw new Error('sharpness fixture');

