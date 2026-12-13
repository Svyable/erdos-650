// Exhaustive one-mark repair, with full progression and CRT checks.
#include <algorithm>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using Rows=map<int,vector<int>>;
Rows rows(int n,const vector<int>& g,const vector<char>&has){
 Rows R;
 for(int u:g){if(u>n)break;for(int v:g){if(v<=n)continue;if(v>2*n||v-u>n)break;
  int a=v-u;bool ok=true;for(int w=u-a;w>0;w-=a)if(!has[w]){ok=false;break;}
  if(ok)for(int w=v+a;w<3*n;w+=a)if(!has[w]){ok=false;break;}
  if(ok){int r=(a-u%a)%a;auto& vs=R[a];if(find(vs.begin(),vs.end(),r)==vs.end())vs.push_back(r);}
 }}return R;
}
bool compatible(const pair<int,int>&a,const pair<int,int>&b){return (a.second-b.second)%gcd(a.first,b.first)==0;}
bool select16(const vector<pair<int,vector<int>>>& rows,int i,vector<pair<int,int>>& chosen){
 if(chosen.size()==16)return true;
 if(chosen.size()+rows.size()-i<16)return false;
 for(int r:rows[i].second){pair<int,int> p={rows[i].first,r};bool ok=true;for(auto x:chosen)if(!compatible(p,x)){ok=false;break;}if(ok){chosen.push_back(p);if(select16(rows,i+1,chosen))return true;chosen.pop_back();}}
 return select16(rows,i+1,chosen);
}
struct Stats{long long tested=0,relaxed16=0,crt16=0;int best=0;map<int,long long> hist;};
void test(int n,vector<int> g,Stats& st){
 sort(g.begin(),g.end());if(g.size()!=15||adjacent_find(g.begin(),g.end())!=g.end()||g.front()<=0||g.back()>=3*n)throw runtime_error("bad marks");
 vector<char> has(3*n);for(int z:g)has[z]=1;
 Rows R=rows(n,g,has);int count=R.size();st.tested++;st.hist[count]++;
 if(count>st.best){st.best=count;cout<<"BEST "<<count<<" N="<<n<<" marks=";for(int z:g)cout<<z<<",";cout<<"\n";}
 if(count<16)return;
 st.relaxed16++;vector<pair<int,vector<int>>> rr(R.begin(),R.end());vector<pair<int,int>> chosen;
 if(select16(rr,0,chosen)){st.crt16++;cout<<"CRT16 N="<<n<<" rows=";for(auto [a,r]:chosen)cout<<a<<":"<<r<<",";cout<<" marks=";for(int z:g)cout<<z<<",";cout<<"\n"<<flush;}
}
void report(const char* name,const Stats& s){cout<<name<<" tested="<<s.tested<<" max_gaps="<<s.best<<" relaxed16="<<s.relaxed16<<" crt16="<<s.crt16<<"\n";for(auto [a,c]:s.hist)cout<<a<<":"<<c<<" ";cout<<"\n";}
int main(){
 vector<int> tight={170,178,182,190,198,202,585,589,591,595,980,988,992,1000,1012};
 vector<int> lemm={900,1080,1110,1140,1320,1350,2696,2711,2801,2816,4072,4252,4282,4312,4492,4522};
 Stats A,B;
 test(421,tight,A);
 for(int i=0;i<15;i++)for(int z=1;z<3*421;z++)if(find(tight.begin(),tight.end(),z)==tight.end()){auto g=tight;g[i]=z;test(421,g,A);}
 for(int i=0;i<16;i++){auto g=lemm;g.erase(g.begin()+i);test(1811,g,B);}
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int z=1;z<3*1811;z++)if(find(lemm.begin(),lemm.end(),z)==lemm.end()){
  vector<int> g;for(int k=0;k<16;k++)if(k!=i&&k!=j)g.push_back(lemm[k]);g.push_back(z);test(1811,g,B);
 }
 report("tight15",A);report("lemm17",B);
 if(A.tested!=18706||B.tested!=649936||A.best!=15||B.best!=15||A.relaxed16||B.relaxed16)throw runtime_error("certificate drift");
}
