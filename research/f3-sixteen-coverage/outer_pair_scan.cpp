// Exploratory rank-order scan. C++17; not a coverage certificate.
#include <algorithm>
#include <array>
#include <iostream>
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
void check(int n){
 long long profiles=0, old=0,cut=0,checked=0;bool first=true;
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
   for(std::size_t i=0;i<rows.size();i++)for(std::size_t j=0;j<i;j++){
     auto &a=rows[i],&b=rows[j];
     if(!pairfit(a,b))continue;
     ++x;bool found=false;
     for(auto &c:a.cand){
       for(auto &d:b.cand){++checked;if(fits(c,d)){found=true;break;}}
       if(found)break;
     }
     if(found)continue;
     ++y;
     if(first && a.cand.size()==1&&b.cand.size()==1){
       for(auto *p:{&a,&b}){for(int v:p->p) std::cerr<<v<<',';std::cerr<<' ';}
       std::cerr<<" n="<<n<<" L="<<L<<" H="<<H<<" aligned="<<s<<'\n';first=false;
     }
   }
   old+=x;cut+=y;
   std::cout<<n<<' '<<L<<' '<<H<<' '<<s<<' '<<x<<' '<<y<<'\n';
 }
 std::cerr<<"n="<<n<<" profiles="<<profiles<<" baseline="<<old<<" extension_tests="<<checked<<" rejected="<<cut<<'\n';
}
int main(){
  if (!fits(cuts({0,2,4,6,8,10,12}),cuts({0,3,6,9,12}))) return 1; // coordinates equal ranks
  check(14);check(15);
}
