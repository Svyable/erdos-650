"use strict";
function replay(){
 const must=(v,m)=>{if(!v)throw Error(m)};
 const choose2=n=>n*(n-1)/2;
 function C(M,h,j,nu){let c=0;for(let k=2;k<=j;k++)if(k%2===0||(h>0&&(h+1)*k>M-1&&3*j+nu<=2*(h+1)*k))c++;return c}
 let profiles=[],profileChecks=0;
 for(let q=14;q<=16;q++)for(let t=0;t<=5;t++){const M=q-1-t;for(let h=0;h<=t;h++)for(let j=2;j<=Math.floor(2*(M+1)/3);j++)for(let nu=0;nu<=1;nu++){
  const ok=nu===0?2*(M-1)<3*j&&3*j<=2*(M+1):3*j<2*(M+1)&&2*(M-1)<3*(j+1);
  if(!ok)continue;profileChecks++;
  const cap=C(M,h,j,nu)+choose2(t)-choose2(h)+nu;
  if(cap>=q){must(cap===q,"non-tight profile");profiles.push([q,t,h,j,nu]);}
 }}
 must(JSON.stringify(profiles)===JSON.stringify([[14,5,1,5,1],[14,5,1,6,0],[14,5,2,5,1],[14,5,2,6,0],[15,5,1,6,1]]),"residual profiles");
 const menu=(N,x,b)=>{let ans=[];for(let u=(Math.floor(x/b)+1)*b;u<x+3*N;u+=b)ans.push(u);return ans};
 let menuChecks=0,half=0,exception=0,co=0;
 for(let N=1;N<=45;N++)for(let x=1;x<=3*N+4;x++)for(let a=1;a<=N;a++){
  const A=menu(N,x,a),M=A.length,j=Math.floor(2*N/a),nu=(2*N)%a===0?0:1;
  must((M-1)*a<3*N&&3*N<=(M+1)*a,"anchor length");
  for(let b=a;b<=N;b++){
   const B=menu(N,x,b);const off=B.filter(u=>u%a!==0);
   if((2*b)%a===0){co++;const k=2*b/a,h=off.filter(u=>(2*u)%a===0).length;must(k>=2&&k<=j,"commensurate index");if(k%2){must(h>0&&(h+1)*k>M-1&&3*j+nu<=2*(h+1)*k,"odd cap");}continue;}
   if(B.length===2){must(b===N&&x%N===0&&nu===1,"exception");exception++;continue;}
   must(B.length>=3,"menu count");
   let pairs=[];for(let i=0;i+1<B.length;i++)if(B[i]%a!==0&&B[i+1]%a!==0)pairs.push([B[i],B[i+1]]);
   if(pairs.length===0){half++;must(B.length===3&&B[0]%a!==0&&B[1]%a===0&&B[2]%a!==0&&2*b>N&&4*b>=3*N,"half-only");pairs=[[B[0],B[2]]];}
   for(const [u,v] of pairs){must(u%a!==v%a&&v-u>=a,"pair residue/gap");if(v-u>N){must(2*(v-u)>=3*N&&(u+v)%a===0,"long geometry");}}
   menuChecks++;
  }
 }
 let geometryChecks=0;
 for(let a=2;a<=8;a+=2)for(let N=1;N*3<=10*a;N++){
  if(N*3<=7*a)continue;
  for(let r=1;r<a;r++)for(let d1=a;d1<3*N;d1++)for(let d2=a;d1+d2<3*N;d2++)for(let d3=a;d1+d2+d3<3*N;d3++)for(let d4=a;d1+d2+d3+d4<3*N;d4++){
   const X=[r,r+d1,r+d1+d2,r+d1+d2+d3,r+d1+d2+d3+d4],R=X.map(u=>u%a),h=R.filter(v=>2*v===a).length;
   if(R.includes(0)||!(h===1||h===2&&N<=3*a))continue;
   if(new Set(R.filter(v=>2*v!==a)).size!==5-h)continue;
   geometryChecks++;
   let ok=true;
   for(let i=0;i<5;i++)for(let k=i+1;k<5;k++){
    if(R[i]===R[k]&&2*R[i]===a)continue;
    const d=X[k]-X[i];if(!(d<=N&&R[i]!==R[k]||d>N&&2*d>=3*N&&d<=2*N&&R[i]!==R[k]&&(R[i]+R[k])%a===0))ok=false;
   }
   must(!ok,"geometric counterexample");
  }
 }
 must(half>0&&exception>0&&co>0&&geometryChecks>0,"missing controls");
 return {profiles,profileChecks,menuChecks,commensurateChecks:co,halfOnlyChecks:half,alignedExceptions:exception,geometryChecks};
}
console.log(JSON.stringify(replay()));
