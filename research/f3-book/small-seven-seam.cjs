"use strict";
// Exact integer scan in sixths of the anchor gcd. Endpoint cell 2j is {j};
// cell 2j+1 is (j,j+1). Width bounds are deliberately relaxed outward.
const gcd=(a,b)=>b?gcd(b,a%b):a;
const mod=(x,f)=>((x%f)+f)%f;
const ranges=(lo,hi,cuts)=>{
  const p=[lo,...[...new Set(cuts)].filter(x=>lo<x&&x<=hi).sort((a,b)=>a-b),hi+1];
  return p.slice(0,-1).map((x,i)=>[x,p[i+1]-1]);
};
let ratios=0,splits=0,boxes=0,peak=[0,0,0];
for(let b=2;b<=48;b++) for(let a=1;a<b;a++){
  if(gcd(a,b)!==1 || 3*b>=4*a)continue;
  ratios++;
  const A=6*a,B=6*b;
  for(let u=0;u<=6;u++){
    const tl=-2*(u+1)*A,th=-2*u*B-1;
    const sl=2*(6-u)*B+1,sh=2*(7-u)*A;
    if(tl>th||sl>sh)continue;
    const core=new Set();
    for(let j=-u;j<=6-u;j++){core.add(j*A);core.add(j*B);}
    if(core.size!==13)continue;
    splits++;
    const opts=new Map(), left=[],right=[];
    for(const p of core)for(const q of core)if(p>q)for(let k=1;k<=3;k++){
      if((p-q)%k)throw Error("off grid");
      const f=(p-q)/k, r=mod(q,f), key=f+":"+r;
      if(5*f<3*B || 3*f>8*A || opts.has(key))continue;
      const points=[];
      for(let z=Math.floor(tl/2)+1;2*z<sh;z++)if(mod(z,f)===r){
        points.push(z);left.push(2*z);right.push(2*z+1);
      }
      opts.set(key,[f,points]);
    }
    for(const [t,tm] of ranges(tl,th,left))for(const [s,sm] of ranges(sl,sh,right)){
      const low=Math.floor(s/2)-Math.ceil(tm/2), high=Math.ceil(sm/2)-Math.floor(t/2);
      if(high<=6*B||low>8*A)continue;
      boxes++;
      const zero=new Set(), one=new Map(), two=new Map();
      const add=(m,key,f)=>{if(!m.has(key))m.set(key,new Set());m.get(key).add(f);};
      for(const [f,pts] of opts.values()){
        if(10*f<low||3*f>high)continue;
        let hits=0; const out=[];
        for(const z of pts)if(t<2*z&&2*z<s){if(core.has(z))hits++;else out.push(z);}
        if(hits<2||hits+out.length<3||out.length>2)continue;
        if(!out.length)zero.add(f);
        else if(out.length===1)add(one,out[0],f);
        else add(two,out.join(","),f);
      }
      let p0=zero.size+1,p1=p0,p2=p0+1;
      const measure=(x,y,f=[])=>new Set([...zero,...(one.get(x)??[]),...(one.get(y)??[]),...f]).size;
      for(const x of one.keys()){
        p1=Math.max(p1,measure(x)+1);
        for(const y of one.keys())p2=Math.max(p2,measure(x,y)+2);
      }
      for(const [key,f] of two){
        const [x,y]=key.split(",").map(Number);p2=Math.max(p2,measure(x,y,f)+2);
      }
      peak=peak.map((v,j)=>Math.max(v,[p0,p1,p2][j]));
    }
  }
}
if(String(peak)!=="5,7,9"||ratios!==176||splits!==890||boxes!==411075)
  throw Error(JSON.stringify({ratios,splits,boxes,peak}));
console.log(JSON.stringify({ratios,splits,boxes,peak}));
