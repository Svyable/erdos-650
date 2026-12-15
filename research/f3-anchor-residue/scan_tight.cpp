// Exhaustive integer-window scan around the PR59 tight 15/15 control.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
const string X="110796530642924944117119659579566385";
int residue(int a){int r=0;for(char c:X)r=(10*r+c-'0')%a;return r;}
struct Matcher {
 int n; vector<int> first,own,seen,assigned; int stamp=0;
 Matcher(int n_,int t,const vector<int>&rs):n(n_),first(n+1),own(3*n,-1),seen(3*n,0),assigned(n+1,0){for(int a=1;a<=n;a++){int r=(rs[a]+t)%a;if(r<0)r+=a;first[a]=a-r;}}
 bool aug(int a){for(int p=first[a];p<3*n;p+=a){if(seen[p]==stamp)continue;seen[p]=stamp;if(own[p]==-1||aug(own[p])){own[p]=a;assigned[a]=p;return true;}}return false;}
 bool run(){for(int a=n;a>=1;a--){++stamp;if(!aug(a))return false;}return true;}
 void verify(){vector<char> used(3*n);for(int a=1;a<=n;a++){int p=assigned[a];if(p<=0||p>=3*n||(p-first[a])%a||p<first[a]||own[p]!=a||used[p])throw runtime_error("invalid matching");used[p]=1;}}
};
int main(){
 int lo=401,hi=441,T=2000;vector<int> rs(hi+1);for(int a=1;a<=hi;a++)rs[a]=residue(a);
 long long total=0;
 for(int n=lo;n<=hi;n++)for(int t=-T;t<=T;t++){Matcher M(n,t,rs);if(!M.run()){cerr<<"deficient or failed augmentation n="<<n<<" t="<<t<<"\n";return 1;}M.verify();total++;}
 cout<<"TIGHT_BASIN_PASS total="<<total<<" perfect="<<total<<"\n";
 if(total!=164041)return 1;
}
