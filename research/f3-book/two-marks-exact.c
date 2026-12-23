// Exact (CRT-correct) threaded-step count for 13-pair windows.
// The d,e pattern depends on lo mod L; a step g at point y needs y ≡ 0 (mod g), which CRT allows iff
// gcd(g,d) | y mod d and gcd(g,e) | y mod e. Steps at y2 need y1 ≡ -D (mod g'); pairwise gcd(g,g') | D.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static char D_[400],E_[400];
int N,Lw,d,e,lo,hi;
static int onlat(int z){return D_[z-lo]||E_[z-lo];}
// returns 1 if g is a candidate threaded step through point y (single) given marks set {y1,y2}; kind via *both
static int candidate(int g,int y,int y1,int y2,int *both){
  if(3*g<N||g>=N||(2*g)%d==0||(2*g)%e==0) return 0;
  if(gcd(g,d)>1 && (y%d)%gcd(g,d)) return 0;
  if(gcd(g,e)>1 && (y%e)%gcd(g,e)) return 0;
  int first=y; while(first-g>=lo) first-=g;
  int hs[16],h=0,b=0;
  for(int z=first;z<=hi;z+=g){ hs[h++]=z; if(!onlat(z)){ if(z!=y1&&z!=y2) return 0; } if(z==y1||z==y2) b++; }
  for(int i=0;i+2<h;i++){ int ok=0; for(int k=i;k<=i+2;k++) if(hs[k]==y1||hs[k]==y2) ok=1; if(!ok) return 0; }
  *both=(b==2); return 1;
}
int main(int argc,char**argv){
  int Nmax=atoi(argv[1]); long wins=0; int best[3]={0,0,0};
  for(N=3;N<=Nmax;N++) for(Lw=3*N-1;Lw<=3*N;Lw++)
  for(d=(N+2)/3;d<N;d++) for(e=(N+2)/3;e<=N;e++){ if(e==d) continue;
    int L=d/gcd(d,e)*e;
    for(lo=1;lo<=L;lo++){ hi=lo+Lw-1; int hp=0,hq=0,c=0;
      for(int z=lo;z<=hi;z++){D_[z-lo]=(z%d==0);E_[z-lo]=(z%e==0);hp+=D_[z-lo];hq+=E_[z-lo];c+=D_[z-lo]&&E_[z-lo];}
      int sh = (hp==8&&hq==6&&c==1)?0:(hp==8&&hq==5&&c==0)?1:(hp==7&&hq==6&&c==0)?2:-1;
      if(sh<0) continue; wins++;
      int need = (sh==2)?7:6;
      int off[400],no=0; for(int z=lo;z<=hi;z++) if(!onlat(z)) off[no++]=z;
      for(int i=0;i<no;i++) for(int j=i+1;j<no;j++){ int y1=off[i],y2=off[j],D=y2-y1;
        int G[64],W[64],n=0,bth; // W: 1 at y1, 2 at y2, 3 both
        for(int g=(N+2)/3; g<N; g++){
          if(candidate(g,y1,y1,y2,&bth)){ G[n]=g; W[n]=bth?3:1; n++; }
          else if(candidate(g,y2,y1,y2,&bth) && !bth){ G[n]=g; W[n]=2; n++; }
        }
        // a both-mark step found from y1 is the same step from y2; single ones at y2 need y1 ≡ -D mod g: CRT handled via y2 residues
        if(n<=best[sh]) continue;
        // exact: max subset with pairwise gcd(g,g') | D when one is at y1 (or both) and the other at y2 (or both)... 
        int bestsub=0;
        for(int m=1;m<(1<<n);m++){ int k=__builtin_popcount(m); if(k<=bestsub) continue; int ok=1;
          for(int a=0;a<n&&ok;a++) if(m>>a&1) for(int b=a+1;b<n&&ok;b++) if(m>>b&1){
            int ra = (W[a]==2)? (( -D % G[a]) + G[a])%G[a] : 0; // required y1 mod g
            int rb = (W[b]==2)? (( -D % G[b]) + G[b])%G[b] : 0;
            int gg=gcd(G[a],G[b]); if((ra-rb)%gg) ok=0; }
          if(ok) bestsub=k; }
        if(bestsub>best[sh]){ best[sh]=bestsub; printf("shape %d new max %d (need<=%d): N=%d Lw=%d d=%d e=%d lo=%d y1=%d y2=%d steps:",sh,bestsub,need,N,Lw,d,e,lo,y1,y2);
          for(int a=0;a<n;a++) printf(" %d%s",G[a],W[a]==1?"a":W[a]==2?"b":"ab"); printf("\n"); fflush(stdout);}
      }
    }}
  printf("windows %ld; max threaded: (8,6,1) %d  (8,5,0) %d  (7,6,0) %d\n",wins,best[0],best[1],best[2]);
}
