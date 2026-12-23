// Refined scan: 13-mark pair shapes 861/850/760 in integer windows [lo,hi], hi-lo+1 in {3N-1,3N}.
// For every pair Y={y1<y2} of non-lattice points, threaded steps g: N/3<=g<N, d∤2g, e∤2g,
// every hit in P∪Q∪Y. Category: both / single(h,pos). Reports maxima and per-wallet loads.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int D[400],E[400];
int main(int argc,char**argv){
  int Nmax=atoi(argv[1]);
  int mxT=0, mxW=0, mxBoth=0, mxCat[8][8]; memset(mxCat,0,sizeof mxCat);
  long cfg=0;
  for(int N=3;N<=Nmax;N++) for(int Lw=3*N-1;Lw<=3*N;Lw++)
  for(int d=(N+2)/3;d<=N;d++) for(int e=(N+2)/3;e<=N;e++){ if(e==d) continue;
    int per=d*e; // P,Q phase period divides lcm(d,e) <= d*e
    for(int A=0;A<per+3*N;A++){
      int lo=A+1,hi=A+Lw,hp=0,hq=0,cnt=0,c=0;
      for(int z=lo;z<=hi;z++){D[z-lo]=(z%d==0);E[z-lo]=(z%e==0);hp+=D[z-lo];hq+=E[z-lo];cnt+=D[z-lo]||E[z-lo];c+=D[z-lo]&&E[z-lo];}
      if(cnt!=13||hp<hq) continue;
      int sh=hp*100+hq*10+c; if(sh!=861&&sh!=850&&sh!=760) continue;
      cfg++;
      // candidate steps: off-lattice hit positions (<=2) recorded
      int ng=0, G[400], k1[400], o0[400], o1[400], H[400], pos0[400], pos1[400];
      for(int g=(N+2)/3; g<N; g++){
        if((2*g)%d==0||(2*g)%e==0) continue;
        int k=0,h=0,o[2]={-1,-1},ps[2]={-1,-1};
        for(int z=((lo+g-1)/g)*g; z<=hi; z+=g,h++){ if(!(D[z-lo]||E[z-lo])){ if(k<2){o[k]=z;ps[k]=h;} k++; } }
        if(k==0||k>2) continue;
        G[ng]=g;k1[ng]=k;o0[ng]=o[0];o1[ng]=o[1];H[ng]=h;pos0[ng]=ps[0];pos1[ng]=ps[1];ng++;
      }
      // pairs of off-lattice points
      for(int y1=lo;y1<=hi;y1++){ if(D[y1-lo]||E[y1-lo]) continue;
        for(int y2=y1+1;y2<=hi;y2++){ if(D[y2-lo]||E[y2-lo]) continue;
          int T=0,both=0,w1=0,w2=0; int cat[8][8]; memset(cat,0,sizeof cat);
          for(int i=0;i<ng;i++){
            if(k1[i]==2){ if(o0[i]==y1&&o1[i]==y2){T++;both++;} }
            else if(o0[i]==y1||o0[i]==y2){ T++; if(o0[i]==y1)w1++; else w2++; cat[H[i]][pos0[i]]++; }
          }
          if(both>mxBoth) mxBoth=both;
          int w=w1>w2?w1:w2; if(w>mxW) mxW=w;
          for(int a=0;a<8;a++)for(int b=0;b<8;b++) if(cat[a][b]>mxCat[a][b]) mxCat[a][b]=cat[a][b];
          if(T>mxT||(T==mxT&&T>=3&&0)){ mxT=T; printf("T=%d N=%d L=%d d=%d e=%d A=%d y=%d,%d steps:",T,N,Lw,d,e,A,y1,y2);
            for(int i=0;i<ng;i++){ if((k1[i]==2&&o0[i]==y1&&o1[i]==y2)||(k1[i]==1&&(o0[i]==y1||o0[i]==y2))) printf(" %d(h%d,p%d,k%d)",G[i],H[i],pos0[i],k1[i]); }
            printf("\n"); }
        }}
    }}
  printf("configs %ld  maxT %d  maxBoth %d  maxSingleOneWallet %d\n",cfg,mxT,mxBoth,mxW);
  for(int a=0;a<8;a++)for(int b=0;b<8;b++) if(mxCat[a][b]) printf("single h=%d pos=%d : max %d per Y-pair\n",a,b,mxCat[a][b]);
}
