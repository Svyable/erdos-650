// Exact per-point census: at one off-lattice y, single-mark threaded steps (other hits all on lattices).
// CRT: each step individually needs gcd(g,d)|y mod d, gcd(g,e)|y mod e; steps at one y are jointly compatible.
#include <stdio.h>
#include <stdlib.h>
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static char D_[400],E_[400];
int main(int argc,char**argv){
  int Nmax=atoi(argv[1]); int mx[3][5]={{0}}; long cntv[3][8]={{0}}; static long combo[3][6];
  for(int N=3;N<=Nmax;N++) for(int Lw=3*N-1;Lw<=3*N;Lw++)
  for(int d=(N+2)/3;d<N;d++) for(int e=(N+2)/3;e<=N;e++){ if(e==d) continue;
    int L=d/gcd(d,e)*e;
    for(int lo=1;lo<=L;lo++){ int hi=lo+Lw-1,hp=0,hq=0,c=0;
      for(int z=lo;z<=hi;z++){D_[z-lo]=(z%d==0);E_[z-lo]=(z%e==0);hp+=D_[z-lo];hq+=E_[z-lo];c+=D_[z-lo]&&E_[z-lo];}
      int sh=(hp==8&&hq==6&&c==1)?0:(hp==8&&hq==5&&c==0)?1:(hp==7&&hq==6&&c==0)?2:-1; if(sh<0) continue;
      for(int y=lo;y<=hi;y++){ if(D_[y-lo]||E_[y-lo]) continue;
        int F=0,B=0,M=0,tot=0;
        for(int g=(N+2)/3; g<N; g++){ if(3*g<N||(2*g)%d==0||(2*g)%e==0) continue;
          if((y%d)%gcd(g,d)||(y%e)%gcd(g,e)) continue;
          int first=y; while(first-g>=lo) first-=g; int hs[16],h=0,ok=1,pos=-1;
          for(int z=first;z<=hi;z+=g){ if(z==y) pos=h; else if(!(D_[z-lo]||E_[z-lo])) ok=0; hs[h++]=z; }
          if(!ok) continue; for(int i=0;i+2<h;i++) if(!(pos>=i&&pos<=i+2)) ok=0; if(!ok) continue;
          tot++; if(pos==0) F++; else if(pos==h-1) B++; else M++;
        }
        if(tot>mx[sh][0]){mx[sh][0]=tot; printf("sh%d per-y %d: N=%d Lw=%d d=%d e=%d lo=%d y=%d F%d B%d M%d\n",sh,tot,N,Lw,d,e,lo,y,F,B,M);}
        if(F+B>mx[sh][1]) mx[sh][1]=F+B; if(M>mx[sh][2]) mx[sh][2]=M;
        if(tot<8) cntv[sh][tot]++; if(tot==2){ int k=(F==2)?0:(B==2)?1:(M==2)?2:(F&&M)?3:(B&&M)?4:5; combo[sh][k]++; }
      }}}
  for(int s=0;s<3;s++) printf("shape %d combos FF %ld BB %ld MM %ld FM %ld BM %ld FB %ld\n",s,combo[s][0],combo[s][1],combo[s][2],combo[s][3],combo[s][4],combo[s][5]); for(int s=0;s<3;s++) printf("shape %d: max per y %d, max ends %d, max mirrors %d; dist %ld %ld %ld %ld %ld\n",s,mx[s][0],mx[s][1],mx[s][2],cntv[s][0],cntv[s][1],cntv[s][2],cntv[s][3],cntv[s][4]);
}
