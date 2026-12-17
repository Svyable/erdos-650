function rank(E,P,N,u,v){
 const seenOwner=new Map();
 function go(i,seen){for(const x of N[i])if(u<x&&x<v&&!seen.has(x)){seen.add(x);if(!seenOwner.has(x)||go(seenOwner.get(x),seen)){seenOwner.set(x,i);return true;}}return false;}
 return E.filter(i=>go(i,new Set())).length;
}
function find(P,A,N,u,v){
 const E=A.map((_,i)=>i).filter(i=>3n*A[i]<=v-u);
 const tests=E.length===A.length?E.map(j=>E.filter(i=>i!==j)):[E];
 return tests.find(S=>rank(S,P,N,u,v)<S.length);
}
const P17=[[0,3],[3,0],[0,7],[0,10],[4,3],[3,7],[7,0],[3,10],[7,3],[4,10],[10,0],[7,7],[10,3],[7,10],[10,7],[14,0],[14,3]].map(e=>e.map(BigInt));
let Q=1n; for(let x=2n;x<=63n;x++)Q*=x;
const M=190n*Q+1n, L=3n*(M+63n*Q),
 A=P17.map(([w,v])=>M+Q*(2n*w+v)),N=P17.map(([w,v],i)=>{let a=M-2n*Q*w;return [a,a+A[i],a+2n*A[i]]});
const P=[0n,...[...new Set(N.flat())].sort((a,b)=>a<b?-1:1),L]; let tried=0;
for(let j=0;j<P.length;j++)for(let k=j+1;k<P.length;k++){if(find(P,A,N,P[j],P[k]))throw Error('17 control');tried++;}
const witness=find([0n,2n,3n,10n],[1n,2n,4n],[[2n],[2n],[3n]],0n,10n);
if(witness.length!==2)throw Error('ownership check');
let seed=1950,rr=n=>((seed=(1664525*seed+1013904223)>>>0)>>>8)%n,cases=0,strict=0,allBounds=0;
for(let t=0;t<360;t++){
 const D=8+rr(10),a=[...new Set(Array.from({length:2+rr(5)},()=>1+rr(6)))].map(BigInt);if(a.length<2)continue;
 const bg=Array.from({length:D-1},(_,i)=>i+1).filter(()=>rr(3)>0).map(BigInt),nm=a.map(()=>bg.filter(()=>rr(2)>0));
 const M=[0n,...new Set(nm.flat()),BigInt(D)].sort((a,b)=>a<b?-1:1);
 let literal=false,compressed=false;
 for(let u=0;u<D;u++)for(let v=u+1;v<=D;v++){
  const U=BigInt(u),V=BigInt(v); const bad=find(M,a,nm,U,V);
  let brute=false;
  for(let m=1;m<(1<<a.length)-1;m++){
    const S=a.map((_,i)=>i).filter(i=>(m>>i)&1);
    if(S.some(i=>3n*a[i]>V-U))continue;
    const nei=new Set(S.flatMap(i=>nm[i].filter(x=>U<x&&x<V)));
    if(nei.size<S.length)brute=true;
  }
  if(Boolean(bad)!==brute)throw Error('Hall/compression mismatch');
  literal||=brute;allBounds++;
  if(brute&&bad.length<=M.filter(x=>U<x&&x<V).length)strict++;
 }
 for(let i=0;i<M.length;i++)for(let j=i+1;j<M.length;j++)if(find(M,a,nm,M[i],M[j]))compressed=true;
 if(literal!==compressed)throw Error('endpoint compression mismatch');
 cases++;
}
console.log({cases,allBounds,strict,fixtureIntervals:tried,fixtureRank:rank(A.map((_,i)=>i),P,N,0n,L),witness});
