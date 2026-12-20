// Exploratory exact rank-order scan. C++17; not a coverage certificate.
#include <algorithm>
#include <bitset>
#include <array>
#include <iostream>
#include <stdexcept>
#include <cstdint>
#include <vector>
using Row=std::vector<int>;
struct Cut{int l,m,r,a,b;};
std::vector<Cut> cuts(const Row& p){
  std::vector<Cut> R;
  for(int i=0;i<(int)p.size();i++)for(int j=i+1;j<(int)p.size();j++)for(int k=j+1;k<(int)p.size();k++)
    R.push_back({p[i],p[j],p[k],j-i,k-i});
  return R;
}
bool fits(const std::vector<Cut>&p,const std::vector<Cut>&q){
  for(auto a:p)for(auto b:q){
    if(a.l<=b.l&&a.r<=b.r&&a.a*b.b<=b.a*a.b &&
       (a.m>b.m||(a.m==b.m&&(a.l<b.l||a.r<b.r||a.a*b.b<b.a*a.b))))return false;
    if(b.l<=a.l&&b.r<=a.r&&b.a*a.b<=a.a*b.b &&
       (b.m>a.m||(a.m==b.m&&(b.l<a.l||b.r<a.r||b.a*a.b<a.a*b.b))))return false;
  }
  return true;
}
struct Pattern{
 Row p;
 std::vector<Cut> base;
 std::vector<std::vector<Cut>> cand;
 Pattern(Row q,int n):p(q),base(cuts(q)){
   if(q.size()!=5) {cand.push_back(base);return;}
   for(int w=0;w<q.front();w++)for(int z=q.back()+1;z<n;z++){
     Row v=q; v.insert(v.begin(),w);v.push_back(z);cand.push_back(cuts(v));
   }
 }
};
bool pairfit(const Pattern&a,const Pattern&b){
 if(a.p[0]==b.p[0]&&a.p[1]==b.p[1])return false;
 if(a.p.back()==b.p.back()&&a.p[a.p.size()-2]==b.p[b.p.size()-2])return false;
 return fits(a.base,b.base);
}
constexpr int MAX=1500;
struct Ratio{int n=1,d=0;bool strict=false;};
Ratio cap(const Row&p,const Row&q){
 Ratio r;
 for(int a=0;a<(int)p.size();a++)for(int b=0;b<(int)q.size();b++) if(p[a]>=q[b])
   for(int c=a+1;c<(int)p.size();c++)for(int d=b+1;d<(int)q.size();d++)if(p[c]<=q[d]){
     bool z=p[a]>q[b]||p[c]<q[d];int v=(d-b)*r.d-(c-a)*r.n;
     if(v<0||(v==0&&z&&!r.strict))r={d-b,c-a,z};
   }
 return r;
}
bool cycle(Ratio a,Ratio b,Ratio c){
 if(!a.d||!b.d||!c.d)return false;
 int z=a.n*b.n*c.n-a.d*b.d*c.d;
 return z<0||(z==0&&(a.strict||b.strict||c.strict));
}
void check(int n){
 long long profiles=0, old=0,cut=0,checked=0;bool first=true; long long all_tri=0, cyc=0, ext_tri=0, ext_cyc=0, shared_cut=0, shared_fresh=0;bool shared_witness=false;
 for(int L=1;L<n-1;L++)for(int H=L+1;H<n;H++)for(int s=0;s<2;s++){
   int T=n+1-s;
   if(L*(H-L-s)<T || (H-L)*(n-H)<T)continue;
   ++profiles;
   long long x=0,y=0;
   std::vector<Pattern> rows;
   for(int i=0;i<L;i++)for(int j=H;j<n;j++)for(int u=L;u<H-s;u++){
     rows.emplace_back(Row{i,u,j},n);
     for(int v=u+1;v<H;v++){
       rows.emplace_back(Row{i,u,v,j},n);
       if(i>0 && j+1<n) for(int t=u+1;t<v;t++)rows.emplace_back(Row{i,u,t,v,j},n);
     }
   }
   auto nv=rows.size();
   if(nv>=MAX) throw std::runtime_error("profile exceeds vertex capacity");
   std::vector<std::bitset<MAX>> g(nv),h(nv); std::vector<Ratio> c(nv*nv);
   std::vector<std::vector<std::uint64_t>> options(nv*nv);
   auto at=[&](int u,int v)->Ratio&{return c[u*nv+v];};
   for(std::size_t i=0;i<rows.size();i++)for(std::size_t j=0;j<i;j++){
     auto &a=rows[i],&b=rows[j];
     if(!pairfit(a,b))continue;
     ++x; g[i].set(j);g[j].set(i);at(i,j)=cap(a.p,b.p);at(j,i)=cap(b.p,a.p);bool found=false;
     for(auto &c:a.cand){
       for(auto &d:b.cand){++checked;if(fits(c,d)){found=true;break;}}
       if(found)break;
     }
     if(found){
       h[i].set(j);h[j].set(i);
       auto &ij=options[i*nv+j]; auto &ji=options[j*nv+i];
       if(a.cand.size()>64 || b.cand.size()>64) throw std::runtime_error("too many completion choices");
       ij.resize(a.cand.size());ji.resize(b.cand.size());
       for(std::size_t w=0;w<a.cand.size();w++) for(std::size_t z=0;z<b.cand.size();z++) if(fits(a.cand[w],b.cand[z])){
           ij[w] |= std::uint64_t{1}<<z;ji[z] |= std::uint64_t{1}<<w;
       }
       continue;
     }
     ++y;
     if(first && a.cand.size()==1&&b.cand.size()==1){
       for(auto *p:{&a,&b}){for(int v:p->p) std::cerr<<v<<',';std::cerr<<' ';}
       std::cerr<<" n="<<n<<" L="<<L<<" H="<<H<<" aligned="<<s<<'\n';first=false;
     }
   }
   for(std::size_t i=0;i<nv;i++)for(auto j=g[i]._Find_next(i);j<nv;j=g[i]._Find_next(j)){
     auto common=g[i]&g[j];
     for(auto k=common._Find_next(j);k<nv;k=common._Find_next(k)){
       ++all_tri;
       bool keep=h[i][j]&&h[j][k]&&h[k][i];
       if(keep)++ext_tri;
       bool bad = cycle(at(i,j),at(j,k),at(k,i)) || cycle(at(i,k),at(k,j),at(j,i));
       if(bad){++cyc;if(keep)++ext_cyc;}
       if(!keep)continue;
       auto &ij=options[i*nv+j];auto &ik=options[i*nv+k];auto &jk=options[j*nv+k];
       bool commonChoice=false;
       for(std::size_t a=0;a<ij.size()&&!commonChoice;a++)
         for(auto m=ij[a];m;m&=m-1)
           if(ik[a]&jk[__builtin_ctzll(m)]){commonChoice=true;break;}
       if(commonChoice)continue;
       ++shared_cut;
       if(bad)continue;
       ++shared_fresh;
       if(!shared_witness){
         shared_witness=true;std::cerr<<"SHARED ";
         for(auto v:{i,j,k}){for(int mark:rows[v].p)std::cerr<<mark<<',';std::cerr<<' ';}
         std::cerr<<" n="<<n<<" L="<<L<<" H="<<H<<" aligned="<<s<<std::endl;
       }
     }
   }
   old+=x;cut+=y;
   std::cout<<n<<' '<<L<<' '<<H<<' '<<s<<' '<<x<<' '<<y<<'\n';
 }
 std::cerr<<"TRI n="<<n<<" total="<<all_tri<<" cyc="<<cyc<<" extended="<<ext_tri<<" extended_cyc="<<ext_cyc<<" shared="<<shared_cut<<" shared_fresh="<<shared_fresh<<std::endl;
 std::cerr<<"n="<<n<<" profiles="<<profiles<<" baseline="<<old<<" extension_tests="<<checked<<" rejected="<<cut<<'\n';
}
int main(){
  if (!fits(cuts({0,2,4,6,8,10,12}),cuts({0,3,6,9,12}))) return 1; // coordinates equal ranks
  check(14);check(15);
}
