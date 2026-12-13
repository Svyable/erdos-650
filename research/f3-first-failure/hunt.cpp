#include <algorithm>
#include <array>
#include <vector>
#include <random>
#include <iostream>
#include <cmath>
#include <chrono>
#include <numeric>
using namespace std;
mt19937_64 rng(20261213);
int rn(int a,int b){return uniform_int_distribution<int>(a,b)(rng);}
struct Result{int exact=0,near1=0,near2=0; vector<pair<int,int>> rows; double score()const{return exact+0.035*near1+0.002*near2;}};
// Count distinct possible step sizes whose entire progression fits in G.
// This is a geometric relaxation. A successful candidate still needs CRT.
Result eval(int N,const vector<int>& G,bool keep=false){
 vector<unsigned char> has(3*N+1,0),best(N+1,3);
 vector<int> owner(N+1,0);
 for(int v:G)has[v]=1;
 for(int i:G){if(i>N)break;for(int j:G){if(j<=N)continue;if(j>2*N||j-i>N)break;int a=j-i, miss=0;
  for(int k=i-a;k>0;k-=a)if(!has[k]&&++miss>=3)break;
  if(miss<3)for(int k=j+a;k<3*N;k+=a)if(!has[k]&&++miss>=3)break;
  if(miss<best[a]){best[a]=miss;owner[a]=i;}
 }}
 Result out;for(int a=1;a<=N;a++){if(best[a]==0){out.exact++;if(keep)out.rows.push_back({a,owner[a]});}else if(best[a]==1)out.near1++;else if(best[a]==2)out.near2++;}return out;
}
int main(int argc,char**argv){int seconds=argc>1?atoi(argv[1]):12;auto t0=chrono::steady_clock::now();vector<int> seed={900,1080,1110,1140,1320,1350,2696,2711,2801,2816,4072,4252,4282,4312,4492,4522};int best=0;long long tested=0;int restarts=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<seconds){
  int N;vector<int> G;
  if(restarts%3==0){N=1811;G=seed;G.erase(G.begin()+rn(0,15));}
  else if(restarts%3==1){N=rn(30,180);while(G.size()<15){int x=rn(1,3*N-1);if(find(G.begin(),G.end(),x)==G.end())G.push_back(x);}}
  else{N=rn(30,220);for(int x:seed){int v=max(1,min(3*N-1,int(round(double(x)*N/1811))));if(find(G.begin(),G.end(),v)==G.end())G.push_back(v);}while(G.size()>15)G.erase(G.begin()+rn(0,G.size()-1));while(G.size()<15){int x=rn(1,3*N-1);if(find(G.begin(),G.end(),x)==G.end())G.push_back(x);}}
  sort(G.begin(),G.end());Result cur=eval(N,G);restarts++;
  for(int it=0;it<25000;it++){
   if(it%1000==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>=seconds)break;
   vector<int> H=G;int pos=rn(0,14),x;int choice=rn(0,9);
   if(choice<5){int u=G[rn(0,14)],v=G[rn(0,14)];int k=rn(-2,3);x=u+k*(v-u);}
   else if(choice<7){x=G[pos]+rn(-max(1,N/20),max(1,N/20));}
   else if(choice<9){int u=G[rn(0,14)],v=G[rn(0,14)];x=(u+v)/2;}
   else x=rn(1,3*N-1);
   if(x<=0||x>=3*N||find(G.begin(),G.end(),x)!=G.end())continue;
   H[pos]=x;sort(H.begin(),H.end());auto ev=eval(N,H);tested++;
   double T=0.035+0.8*(1.0-double(it)/25000);double p=exp((ev.score()-cur.score())/T);
   if(ev.score()>=cur.score()||generate_canonical<double,53>(rng)<p){G=H;cur=ev;}
   if(cur.exact>best){best=cur.exact;cout<<"best "<<best<<" N "<<N<<" marks ";for(int x:G)cout<<x<<",";cout<<"\n"<<flush;}
   if(cur.exact>=16){auto res=eval(N,G,true);cout<<"RELAXED16 N "<<N<<"\n";for(auto [a,u]:res.rows)cout<<a<<","<<u<<"\n";return 0;}
  }
 }
 cout<<"tested "<<tested<<" restarts "<<restarts<<" best "<<best<<"\n";
}
