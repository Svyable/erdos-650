// Exact matching certificates on a bounded rectangle of actual windows.
// Data: Lemm-derived witness from PR47, pinned in local_window.py.
#include <algorithm>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <stdexcept>
#include <vector>
#include <string>
using namespace std;
const string X="10560216278952803440879138996347219778358565593624";
int residue(int a){int r=0;for(char c:X)r=(10*r+c-'0')%a;return r;}
struct Matcher {
 int n; vector<int> first,own,seen,assigned; int stamp=0;
 Matcher(int n_,int t,const vector<int>&rs):n(n_),first(n+1),own(3*n,-1),seen(3*n,0),assigned(n+1,0){for(int a=1;a<=n;a++){int r=(rs[a]+t)%a;if(r<0)r+=a;first[a]=a-r;}}
 bool aug(int a){for(int p=first[a];p<3*n;p+=a){if(seen[p]==stamp)continue;seen[p]=stamp;if(own[p]==-1||aug(own[p])){own[p]=a;assigned[a]=p;return true;}}return false;}
 vector<int> run(int skip=0){vector<int> failed;for(int a=n;a>=1;a--){if(a==skip)continue;++stamp;if(!aug(a))failed.push_back(a);}return failed;}
 set<int> circuit(int a){set<int> C{a};queue<int> Q;Q.push(a);while(!Q.empty()){int b=Q.front();Q.pop();for(int p=first[b];p<3*n;p+=b){int c=own[p];if(c<0)throw runtime_error("augmenting path after max matching");if(C.insert(c).second)Q.push(c);}}return C;}
 void verify(){set<int> used;for(int a=1;a<=n;a++)if(assigned[a]){int p=assigned[a];if(p<=0||p>=3*n||(p-first[a])%a||p<first[a]||own[p]!=a||!used.insert(p).second)throw runtime_error("invalid matching");}}
};
int main(){
 int lo=1790,hi=1830,T=100;vector<int> rs(hi+1);for(int a=1;a<=hi;a++)rs[a]=residue(a);
 long long total=0,perfect=0,one=0,deletions=0;
 const set<int> seed={1361,1376,1451,1466,1481,1496,1556,1571,1586,1601,1616,1676,1691,1706,1721,1796,1811};
 for(int n=lo;n<=hi;n++)for(int t=-T;t<=T;t++){
  Matcher M(n,t,rs);auto F=M.run();M.verify();total++;
  bool expected=1811<=n&&n<=1814&&-11<=t&&t<=-3*(n-1811);
  if(F.empty()){
   if(expected)throw runtime_error("missing known circuit");
   perfect++;continue;
  }
  if(!expected||F.size()!=1)throw runtime_error("unexpected deficient window");
  one++;auto C=M.circuit(F[0]);if(C!=seed)throw runtime_error("new circuit");
  set<int> G;for(int b:C)for(int p=M.first[b];p<3*n;p+=b)G.insert(p);
  if(G.size()!=16)throw runtime_error("incorrect exact neighborhood");
  // Independently replay a perfect matching of ALL remaining labels
  // for each seed deletion. These explicit injections prove uniqueness.
  for(int d:C){Matcher R(n,t,rs);if(!R.run(d).empty())throw runtime_error("seed deletion not matchable");R.verify();if(R.assigned[d])throw runtime_error("deleted label assigned");deletions++;}
 }
 cout<<"WINDOW_RECTANGLE_PASS total="<<total<<" perfect="<<perfect<<" unique17="<<one<<" full_deletions="<<deletions<<"\n";
 if(total!=8241||perfect!=8211||one!=30||deletions!=510)return 1;
}
