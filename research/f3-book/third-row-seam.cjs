'use strict';
// Exact enlarged extension scan: 13 core marks, at least two common marks.
// See THIRTEEN-MARK-SEAM.md for the proof that actual rows are included.

function scan(a,b){
 // Unit = gcd(d,e)/6. t,s are doubled representatives of endpoint cells.
const A=6*a,B=6*b,P=A*b;
let totals=[0,0,0],stats={},cells=0,maxcases={};
const lo=j=>j>>1,hi=j=>(j+1)>>1;
function row(t,s,f,v=0){
 const out=[];for(let i=Math.floor((t-2*v)/(2*f))+1;2*(v+i*f)<s;i++)out.push(v+i*f);return out;
}
for(let t=0;t<2*P;t++)for(let s=t+1;s<=t+20*A+2;s++){
 const wl=lo(s)-hi(t),wh=hi(s)-lo(t);
 if(wl>10*A)continue;
 const L=row(t,s,A),H=row(t,s,B);
 if(L.length+H.length<15)continue;
 const core=new Set([...L,...H]);if(core.size!==13)continue;
 cells++;
 const C=new Map(), uni=new Set();
 for(let f=Math.max(1,Math.ceil(wl/10));3*f<=wh;f++){
  const visited=new Set();
  for(const v of core){const r=((v%f)+f)%f;if(visited.has(r))continue;visited.add(r);
   const arr=row(t,s,f,r),off=arr.filter(v=>!core.has(v));
   if(arr.length<3||off.length>2||arr.length-off.length<2)continue;
   const key=off.join(',');if(!C.has(key))C.set(key,new Set());C.get(key).add(f);off.forEach(v=>uni.add(v));
  }
 }
 const base=C.get('')||new Set(); const vs=[...uni].sort((a,b)=>a-b);
 // A feasible exterior set either contains a recorded point or pays no grid charge.
 let scores=[base.size,base.size,base.size], arg=[];
 for(let i=0;i<vs.length;i++){
  let o=new Set([...base,...(C.get(String(vs[i]))||[])]);
  scores[1]=Math.max(scores[1],o.size);
  if(o.size>scores[2]){scores[2]=o.size;arg=[vs[i]]}
  for(let j=i+1;j<vs.length;j++){
   const p=new Set([...o,...(C.get(String(vs[j]))||[]),...(C.get([vs[i],vs[j]].join(','))||[])]);
   if(p.size>scores[2]){scores[2]=p.size;arg=[vs[i],vs[j]]}
  }
 }
 scores=scores.map((x,k)=>x+1+(k===2?1:0));
 for(let i=0;i<3;i++)if(scores[i]>totals[i]){totals[i]=scores[i];maxcases[i]={L,H,t,s,arg,scores,C:[...C].map(([k,v])=>[k,[...v]])}}
 const key=L.length+','+scores.join(','); stats[key]=(stats[key]||0)+1;
}
return {totals,stats,cells,maxcases};
}

function gcd(a,b) { return b ? gcd(b,a%b) : a; }
function requireFact(ok,msg) { if(!ok) throw new Error(msg); }
function replay(){
 let cells=0, maxima=[0,0,0];
 const ratios=[];
 for(let b=2;b<=9;b++) for(let a=1;a<b;a++){
  if(gcd(a,b)!==1||3*b>10*a) continue;
  const r=scan(a,b);
  if(!r.cells) continue;
  cells+=r.cells;
  maxima=maxima.map((x,k)=>Math.max(x,r.totals[k]));
  ratios.push([a,b,r.cells,r.totals]);
  r.totals.forEach((score,k)=>requireFact(score<14+k,
    'unclosed exterior capacity: '+JSON.stringify({a,b,k,score,witness:r.maxcases[k]})));
 }
 requireFact(cells===33150,'13-mark coverage count changed: '+cells);
 requireFact(maxima.join(',')==='7,8,10','relaxed maxima changed: '+maxima);
 return {cells, maxima, ratios};
}

console.log('THIRTEEN_MARK_SEAM_PASS', JSON.stringify(replay()));
