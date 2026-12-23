// Per-wallet load: for 13-pair configs and Y={y1,y2}, count steps g in [ceil(N/3),N] with every
// hit in P∪Q∪Y that hit y1 (resp y2). Also count free steps (all hits in P∪Q).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int D[400],E[400];
int main(int argc,char**argv){
  int Nmax=atoi(argv[1]); int mxW=0,mxF=0,mxTY=0,mxS=0; long cfg=0;
  int mxFsh[1000]; memset(mxFsh,0,sizeof mxFsh);
  for(int N=3;N<=Nmax;N++) for(int Lw=3*N-1;Lw<=3*N;Lw++)
  for(int d=(N+2)/3;d<=N;d++) for(int e=(N+2)/3;e<=N;e++){ if(e==d) continue;
    for(int A=0;A<d*e+3*N;A++){
      int lo=A+1,hi=A+Lw,hp=0,hq=0,cnt=0,c=0;
      for(int z=lo;z<=hi;z++){D[z-lo]=(z%d==0);E[z-lo]=(z%e==0);hp+=D[z-lo];hq+=E[z-lo];cnt+=D[z-lo]||E[z-lo];c+=D[z-lo]&&E[z-lo];}
      if(cnt!=13||hp<hq) continue;
      int sh=hp*100+hq*10+c; if(sh!=861&&sh!=850&&sh!=760) continue;
      cfg++;
      int ng=0,o0[400],o1[400],k1[400]; int F=0;
      for(int g=(N+2)/3; g<=N; g++){
        int k=0,o[2]={-1,-1};
        for(int z=((lo+g-1)/g)*g; z<=hi; z+=g){ if(!(D[z-lo]||E[z-lo])){ if(k<2)o[k]=z; k++; } }
        if(k==0){F++;continue;} if(k>2) continue;
        o0[ng]=o[0];o1[ng]=o[1];k1[ng]=k;ng++;
      }
      if(F>mxF){mxF=F;} if(F>mxFsh[sh]) mxFsh[sh]=F;
      for(int y1=lo;y1<=hi;y1++){ if(D[y1-lo]||E[y1-lo]) continue;
        for(int y2=y1+1;y2<=hi;y2++){ if(D[y2-lo]||E[y2-lo]) continue;
          int w1=0,w2=0,ty=0;
          for(int i=0;i<ng;i++){
            int ok = (k1[i]==1&&(o0[i]==y1||o0[i]==y2)) || (k1[i]==2&&o0[i]==y1&&o1[i]==y2);
            if(!ok) continue; ty++;
            if(o0[i]==y1||(k1[i]==2&&o1[i]==y1)) w1++;
            if(o0[i]==y2||(k1[i]==2&&o1[i]==y2)) w2++;
          }
          int w=w1>w2?w1:w2; if(w>mxW){mxW=w; printf("wallet %d: N=%d L=%d d=%d e=%d A=%d y=%d,%d F=%d\n",w,N,Lw,d,e,A,y1,y2,F);}
          if(ty>mxTY) mxTY=ty; if(ty+F>mxS){mxS=ty+F; printf("S=%d (F=%d,TY=%d) N=%d L=%d d=%d e=%d A=%d y=%d,%d\n",mxS,F,ty,N,Lw,d,e,A,y1,y2);}
        }}
    }}
  printf("configs %ld maxWallet %d maxFree %d (861:%d 850:%d 760:%d) maxThroughY %d maxS %d\n",cfg,mxW,mxF,mxFsh[861],mxFsh[850],mxFsh[760],mxTY,mxS);
}
