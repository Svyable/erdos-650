// Exhaustive normalized bounded-box digit gadget search, m=14,15,16.
// Pruning justified by the product chain decomposition in CHAIN.md.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int pc(U a){return __builtin_popcountll(a);}
int cap(int a,int b,int c){int r=0;for(int i=0;i<min(a,b);i++)r+=min(c,a+b-1-2*i);return r;}
long long pairs=0,nodes=0,exact=0;
vector<U> groups;
bool dfs(int i,int k,U have,int goal){
 ++nodes;
 if(pc(have)>=goal)return true;
 if(!k||i==(int)groups.size())return false;
 int ub=pc(have);
 for(int j=i;j<(int)groups.size()&&j<i+k;j++)ub+=pc(groups[j]);
 if(ub<goal)return false;
 U all=have;for(int j=i;j<(int)groups.size();j++)all|=groups[j];
 if(pc(all)<goal)return false;
 return dfs(i+1,k-1,have|groups[i],goal)||dfs(i+1,k,have,goal);
}
int main(int argc,char**argv){
 int L=argc>1?atoi(argv[1]):14;if(L<1||L>19)return 2;
 vector<vector<int>> sets[21];
 for(int mask=1;mask<(1<<(L+1));mask+=2){
  vector<int>s;for(int i=0;i<=L;i++)if(mask>>i&1)s.push_back(i);sets[s.size()].push_back(s);
 }
 for(int a=1;a<=L+1;a++)for(int b=1;b<=L+1;b++){
  vector<pair<int,int>> goals;
  for(int m=14;m<=16;m++){
   int c=m-1-a-b;
   if(c>0&&min({cap(a,b,c),cap(a,c,b),cap(b,c,a)})>=m)goals.push_back({m,c});
  }
  if(goals.empty())continue;
  cerr<<"profile "<<a<<","<<b<<" pools "<<sets[a].size()*sets[b].size()<<"\n";
  for(auto&W:sets[a])for(auto&V:sets[b]){
   ++pairs;U t[41]={};for(int w:W)for(int v:V)t[w+v]|=U(1)<<(2*w+v);
   groups.clear();for(int i=0;i<=2*L;i++)if(t[i])groups.push_back(t[i]);
   sort(groups.begin(),groups.end(),[](U a,U b){return pc(a)>pc(b);});
   for(auto[m,c]:goals){
    int ub=0;for(int i=0;i<min(c,(int)groups.size());i++)ub+=pc(groups[i]);
    if(ub<m)continue;
    exact++;
    if(dfs(0,c,0,m)){
      cout<<"FOUND "<<m<<"\n";for(int w:W)cout<<w<<",";cout<<"\n";for(int v:V)cout<<v<<",";cout<<"\n";
      return 1;
    }
   }
  }
 }
 cout<<"NO bounded gadget L="<<L<<" pairs="<<pairs<<" exact queries="<<exact<<" nodes="<<nodes<<"\n";
}
