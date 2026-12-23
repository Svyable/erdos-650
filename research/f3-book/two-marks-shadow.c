// Same-shadow / opposite-outcome: shadow = ordered type word of the window's lattice marks
// (D = d only, E = e only, C = both) plus the positions of y1,y2 in that word.
// Outcome = number of threaded steps through Y. Report a shadow seen with outcome 0 and with max.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int D[400],E[400];
#define HS 1000003
typedef struct { unsigned long long key; int mn, mx; char w[40]; int ex[2][6]; } Ent;
static Ent tab[HS];
int main(int argc,char**argv){
  int Nmax=atoi(argv[1]);
  for(int N=3;N<=Nmax;N++) for(int Lw=3*N-1;Lw<=3*N;Lw++)
  for(int d=(N+2)/3;d<=N;d++) for(int e=(N+2)/3;e<=N;e++){ if(e==d) continue;
    for(int A=0;A<d*e+3*N;A++){
      int lo=A+1,hi=A+Lw,hp=0,hq=0,cnt=0,c=0;
      for(int z=lo;z<=hi;z++){D[z-lo]=(z%d==0);E[z-lo]=(z%e==0);hp+=D[z-lo];hq+=E[z-lo];cnt+=D[z-lo]||E[z-lo];c+=D[z-lo]&&E[z-lo];}
      if(cnt!=13||hp<hq) continue;
      int sh=hp*100+hq*10+c; if(sh!=861&&sh!=850&&sh!=760) continue;
      int ng=0,G[400],k1[400],o0[400],o1[400];
      for(int g=(N+2)/3; g<N; g++){
        if((2*g)%d==0||(2*g)%e==0) continue;
        int k=0,o[2]={-1,-1};
        for(int z=((lo+g-1)/g)*g; z<=hi; z+=g){ if(!(D[z-lo]||E[z-lo])){ if(k<2)o[k]=z; k++; } }
        if(k==0||k>2) continue; G[ng]=g;k1[ng]=k;o0[ng]=o[0];o1[ng]=o[1];ng++;
      }
      for(int y1=lo;y1<=hi;y1++){ if(D[y1-lo]||E[y1-lo]) continue;
        for(int y2=y1+1;y2<=hi;y2++){ if(D[y2-lo]||E[y2-lo]) continue;
          char w[40]; int n=0;
          for(int z=lo;z<=hi;z++){ if(z==y1||z==y2) w[n++]='y'; else if(D[z-lo]&&E[z-lo]) w[n++]='C'; else if(D[z-lo]) w[n++]='D'; else if(E[z-lo]) w[n++]='E'; }
          w[n]=0;
          int T=0; for(int i=0;i<ng;i++) if((k1[i]==2&&o0[i]==y1&&o1[i]==y2)||(k1[i]==1&&(o0[i]==y1||o0[i]==y2))) T++;
          unsigned long long h=1469598103934665603ULL; for(int i=0;i<n;i++){h^=w[i];h*=1099511628211ULL;}
          unsigned long long idx=h%HS; while(tab[idx].key&&tab[idx].key!=h) idx=(idx+1)%HS;
          Ent*E2=&tab[idx]; int ex[6]={N,Lw,d,e,A,y1*1000+y2};
          if(!E2->key){E2->key=h;strcpy(E2->w,w);E2->mn=E2->mx=T;memcpy(E2->ex[0],ex,sizeof ex);memcpy(E2->ex[1],ex,sizeof ex);}
          else { if(T<E2->mn){E2->mn=T;memcpy(E2->ex[0],ex,sizeof ex);} if(T>E2->mx){E2->mx=T;memcpy(E2->ex[1],ex,sizeof ex);} }
        }}
    }}
  int best=0; long shad=0,split=0;
  for(long i=0;i<HS;i++) if(tab[i].key){ shad++; if(tab[i].mx>tab[i].mn) split++; if(tab[i].mx-tab[i].mn>best) best=tab[i].mx-tab[i].mn; }
  printf("shadows %ld, with differing outcomes %ld, max spread %d\n",shad,split,best);
  int shown=0;
  for(long i=0;i<HS&&shown<4;i++) if(tab[i].key&&tab[i].mx-tab[i].mn==best){ shown++;
    Ent*t=&tab[i]; printf("%s : T=%d at N=%d L=%d d=%d e=%d A=%d Y=%d ; T=%d at N=%d L=%d d=%d e=%d A=%d Y=%d\n",t->w,
      t->mn,t->ex[0][0],t->ex[0][1],t->ex[0][2],t->ex[0][3],t->ex[0][4],t->ex[0][5],
      t->mx,t->ex[1][0],t->ex[1][1],t->ex[1][2],t->ex[1][3],t->ex[1][4],t->ex[1][5]); }
}
