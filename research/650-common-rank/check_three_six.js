// Exact bounded integer arithmetic on affine coefficients, not a search over N.
// Every operation involves small indices 0..5 and rational roots of three-term equations.
// The only divisions compute gcd-reduced rational numerators/denominators; no floats are used as ratios.
let stats={shape:0,root:0,passed:0,genmax:0,datmax:0,w:null};
const D=[-5,-4,-3,-2,-1,1,2,3,4,5], gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const P=[];for(let i=0;i<15;i++)for(let j=i+1;j<15;j++)for(let k=j+1;k<15;k++)P.push([i,j,k]);
for(const h of D)for(const k of D)for(let l=1;l<=5;l++){
  // d=1, e=z, f=(kz-h)/l. Check open interval: z>1, f>z, f<7/5.
  let lo=[1,1],hi=[7,5];
  for(const [a,b] of [[-h,k-l],[7*l+5*h,-5*k]]){if(b>0 && -a*lo[1]>lo[0]*b)lo=[-a,b];else if(b<0 && a*hi[1]<hi[0]*(-b))hi=[a,-b];else if(!b&&a<=0)hi=[-1,1];}
  if(lo[0]*hi[1]>=hi[0]*lo[1])continue;
  for(let i=0;i<6;i++)for(let j=0;j<6;j++)for(let c=0;c+l<6;c++){
    if(i+h<0||i+h>=6||j+k<0||j+k>=6)continue;
    // Equal-hit rows meet at identical ordinal ranks.
    if(i!==j || c!==i+h || c+l!==j+k)continue;
    // AB=0, AC=h, BC=kz; BC-AC=l*f.
    const m=new Map;
    for(let t=0;t<6;t++)for(const [a,b] of [[(t-i)*l,0],[0,(t-j)*l],[(l+c-t)*h,(t-c)*k]])m.set(a+','+b,[a,b]);
    if(m.size!==15)continue;
    const v=[...m.values()], roots=new Map, gen=new Set;stats.shape++;
    for(const abc of P)for(let z0=0;z0<3;z0++){
      let [a,b]=v[abc[z0]], [d,e]=v[abc[(z0+1)%3]],[f,g]=v[abc[(z0+2)%3]];
      const A=d+f-2*a,B=e+g-2*b;
      if(A===0&&B===0){let x=d-a,y=e-b;if(x<0||(x===0&&y<0)){x=-x;y=-y;}gen.add(x+','+y);}
      else if(B){let n=-A,s=B;if(s<0){n=-n;s=-s;}let g=gcd(n,s); n/=g;s/=g;
       if(n>s&&(k-l)*n>h*s&&5*(k*n-h*s)<7*l*s)roots.set(n+'/'+s,[n,s]);
      }
    }
    stats.genmax=Math.max(stats.genmax,gen.size);
    for(const [n,s] of roots.values()){
      stats.root++;
      const m2=v.map(([a,b])=>a*s+b*n).sort((a,b)=>a-b), unit=l*s, maxstep=k*n-h*s;
      const span=m2.at(-1)-m2[0];
      if(new Set(m2).size!==15 || span>=7*unit)continue;
      // Can fit the 15 marks while excluding the nearest outsiders.
      const outs=[[(-1-i)*l*s,(6-i)*l*s],[(-1-j)*l*n,(6-j)*l*n],[h*l*s+(-1-c)*maxstep,h*l*s+(6-c)*maxstep]];
      const left=Math.max(...outs.map(x=>x[0])),right=Math.min(...outs.map(x=>x[1]));
      if(left>=m2[0]||right<=m2.at(-1)||right-left<3*maxstep)continue;
      const cap=right-left, hits=new Set(m2), gaps=new Set;stats.passed++;
      for(let a of m2)for(let b of m2){let g=b-a;if(g>0&&3*g<=cap&&hits.has(b+g))gaps.add(g);}
      if(gaps.size>stats.datmax){stats.datmax=gaps.size;stats.w={h,k,l,i,j,c,n,s,m2,unit,cap,gaps:[...gaps]};}
    }
  }
}console.log(JSON.stringify(stats));
for (const [key,expected] of Object.entries({shape:20,root:188,passed:118,genmax:8,datmax:10})) {
  if(stats[key]!==expected) throw new Error(key + ': ' + stats[key] + ' != ' + expected);
}
const marks = new Set;
for(const d of [7,8,9])for(let t=36;t<83;t++)if(t%d===0)marks.add(t);
if(marks.size!==15)throw new Error('15-mark positive control changed');
console.log('PASS: 20 rank shapes, 188 rational roots, 118 necessary window passes; max 10 three-AP gaps.');