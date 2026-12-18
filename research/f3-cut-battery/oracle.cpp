// Exact oracle: every rule must accept every family of rows extracted from an actual integer window.
#define main tree_main
#include "cut_tree.cpp"
#undef main
#include <fstream>
#include <sstream>
#include <map>
using namespace std;
struct Obj{ long long N; int n,strict; vector<long long> x; vector<pair<long long,vector<int>>> rows; };
map<string,long long> C;
static bool crtFree(const vector<Block>& F,int L,int H,const vector<vector<int>>& P){
  // same logic as Search::crtClash, on ExactSpan::last_steps
  using Vec=ExactSpan::Vec; int d=F.size();
  auto zero=[](const Vec&v){for(auto a:v) if(a) return false; return true;};
  for(int A=0;A<d;++A)for(int B=0;B<d;++B)if(A!=B){
    const Vec&va=ExactSpan::last_steps[A],&vb=ExactSpan::last_steps[B]; if(zero(vb))continue;
    for(int p=2;p<=6;++p){ bool prop=true; for(int t=0;t<ranks-1;++t) if(va[t]!=p*vb[t]){prop=false;break;}
      if(!prop)continue; C["crt_forced_pairs"]++;
      auto pa=points(F[A]),pb=points(F[B]);
      if(pa.front()>pb.front()||pa.back()<pb.back()) return false;
      vector<int> ma,mb; for(int r:pa) if(r>=L&&r<H) ma.push_back(r); for(int r:pb) if(r>=L&&r<H) mb.push_back(r);
      int prev=-1; for(int r:ma){auto it=find(mb.begin(),mb.end(),r); if(it==mb.end()) return false; int pos=it-mb.begin(); if(prev>=0&&pos-prev!=p) return false; prev=pos;}
    }}
  return true;
}
int main(int argc,char**argv){
  ifstream in(argv[1]); bool ctrl=argc>2; minstd_rand rng(7);
  long long N; int n,strict,m;
  while(in>>N>>n>>strict>>m){
    Obj o{N,n,strict}; o.x.resize(n); for(auto&v:o.x) in>>v;
    for(int r=0;r<m;r++){long long a;int c;in>>a>>c;vector<int>R(c);for(auto&v:R)in>>v;o.rows.push_back({a,R});}
    if(n>ranks) {C["skip_n"]++;continue;}
    C["objects"]++; if(strict) C["objects_strict"]++;
    int L=0,H=0; for(auto v:o.x){L+=v<=N;H+=v<=2*N;}
    vector<Block> F; vector<int> wall; vector<vector<int>> P; vector<long long> step;
    for(auto&[a,R]:o.rows){
      vector<int> mid; int i=-1,j=-1; for(int r:R){ if(o.x[r]<=N) i=r; else if(o.x[r]<=2*N) mid.push_back(r); else if(j<0) j=r; }
      int c=mid.size(); C["rows"]++;
      if(c<1||c>3){C["rows_middle_gt3_skipped"]++;continue;}
      if(i<0||j<0){C["BUG_no_crossing"]++;continue;}
      int u=mid.front(),v=mid.back(); Block b;
      if(c==1) b={{i,u,j},{i,u,j}}; else if(c==2) b={{i,u,v},{u,v,j}}; else b={{i,u,mid[1]},{mid[1],v,j}};
      if(c==3 && !(i>0 && j+1<n)) C["FAIL_long_shape_ends"]++;
      if(c==3){ // seven points: w=i-a, z=j+a are marks
        bool okw=false,okz=false; for(int r:R){ if(o.x[r]==o.x[i]-a) okw=true; if(o.x[r]==o.x[j]+a) okz=true;} if(!(okw&&okz)) C["FAIL_seven_points"]++; else C["ok_seven_points"]++;}
      if(strict && u==H-1) C["FAIL_strict_anchor"]++;
      if(a>N || (strict&&a>=N)) C["FAIL_step_bound"]++;
      bool w=false; for(int r:R) if(o.x[r]==N||o.x[r]==2*N) w=true;
      F.push_back(b); wall.push_back(w); P.push_back(points(b)); step.push_back(a);
      // block points must equal the recorded crossing points and be an AP of step a
      auto pp=points(b); for(size_t t=1;t<pp.size();t++) if(o.x[pp[t]]-o.x[pp[t-1]]!=a) C["FAIL_block_not_ap"]++;
      C["blocks"]++; if(w) C["blocks_wall"]++; C[string("shape_")+char('0'+c)]++;
    }
    int f=F.size(); if(f<2) continue;
    // pair predicates
    for(int p=0;p<f;p++)for(int q=p+1;q<f;q++){
      bool wq=wall[p]||wall[q]; C["pairs"]++; if(wq) C["pairs_wall"]++;
      bool share=false; for(int r:P[p]) if(r>=L&&r<H&&count(P[q].begin(),P[q].end(),r)) share=true;
      if(share) C["pairs_shared_middle"]++;
      if(!compatible(F[p],F[q])) {C["FAIL_compatible"]++; if(wq)C["FAIL_compatible_wall"]++; if(share)C["FAIL_compatible_shared"]++;}
      Pattern A(P[p],n),B(P[q],n);
      if(!fits(A.base,B.base)) C["FAIL_fits"]++;
      if(!extendedCompatible(A,B)) C["FAIL_outer_pair"]++;
    }
    // families: whole and random subsets
    vector<int> idx(f); iota(idx.begin(),idx.end(),0);
    int trials = ctrl? 2000 : 6;
    for(int t=0;t<trials;t++){
      vector<Block> S; vector<int> sub;
      if(t==0) sub=idx; else { for(int r=0;r<f;r++) if(rng()%2) sub.push_back(r); if(sub.size()<2) continue; }
      if((int)sub.size()>ranks+1) continue;
      bool anyw=false; for(int r:sub){S.push_back(F[r]); anyw|=wall[r];}
      C["families"]++; if(anyw) C["families_wall"]++;
      Closure cl(n); auto res=cl.check(S.data(),S.size());
      if(res!=Closure::unresolved){ C["FAIL_closure"]++; if(anyw)C["FAIL_closure_wall"]++; }
      auto es=ExactSpan::check(S.data(),S.size(),true);
      if(es!=ExactSpan::pass){ C[es==ExactSpan::order?"FAIL_sign":"FAIL_equal_step"]++; continue;}
      if(!crtFree(S,L,H,P)) {C["FAIL_crt"]++; if(anyw)C["FAIL_crt_wall"]++;}
    }
    if(ctrl){ // ownership on a minimal deficit: each middle rank owned twice (strict: H-1 once)
      for(int r=L;r<H;r++){int cov=0; for(auto&pp:P) cov+=count(pp.begin(),pp.end(),r); int req=(strict&&r==H-1)?1:2; if(cov<req) C["CTRL_own_fail"]++; else C["CTRL_own_ok"]++;}
      cerr<<"control N="<<N<<" n="<<n<<" L="<<L<<" H="<<H<<" rows="<<f<<"\n";
    }
  }
  for(auto&[k,v]:C) cout<<k<<" "<<v<<"\n";
}
