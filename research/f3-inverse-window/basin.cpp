#include <algorithm>
#include <iostream>
#include <vector>
#include <string>
#include <cstdlib>
using namespace std;
// Actual integer origins x=X+s, even for huge X; no floating arithmetic.
struct Match {
 int N;vector<vector<int>> adj;vector<int> mate,seen;int stamp=0;
 Match(int n,const vector<int>& rem,int shift):N(n),adj(n+1),mate(3*n,-1),seen(3*n,0){
  for(int a=1;a<=n;a++){int residue=((rem[a]+shift)%a+a)%a;int d=a-residue;for(int z=d;z<3*n;z+=a)adj[a].push_back(z);}
 }
 bool aug(int a){for(int z:adj[a]){if(seen[z]==stamp)continue;seen[z]=stamp;if(mate[z]<0||aug(mate[z])){mate[z]=a;return true;}}return false;}
 bool full(){for(int a=N;a>=1;a--){++stamp;if(!aug(a))return false;}
  vector<int> count(N+1,0);
  for(int z=1;z<3*N;z++){int a=mate[z];if(a<0)continue;
    if(find(adj[a].begin(),adj[a].end(),z)==adj[a].end())exit(2);
    ++count[a];
  }
  for(int a=1;a<=N;a++)if(count[a]!=1)exit(2);
  return true;
 }
};
int main(int argc,char**argv){
 if(argc!=5){cerr<<"usage X Nlo Nhi radius\n";return 2;}
 string X=argv[1];int lo=stoi(argv[2]),hi=stoi(argv[3]),radius=stoi(argv[4]);
 vector<int>rem(hi+1);for(int a=1;a<=hi;a++){for(char c:X)rem[a]=(10*rem[a]+c-'0')%a;}
 long long perfect=0,fail=0;
 for(int n=lo;n<=hi;n++)for(int s=-radius;s<=radius;s++){
  Match M(n,rem,s);if(M.full())perfect++;
  else{fail++;cout<<"unmatched window "<<n<<" "<<s<<"\n";}
 }
 cout<<"perfect "<<perfect<<" deficient "<<fail<<"\n";
 return fail?1:0;
}
