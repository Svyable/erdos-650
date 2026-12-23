// For 13-pair configs (shapes 861,850,760) and pairs Y, count fitting labels:
// free = rows inside P∪Q ; through y1 only ; through y2 only ; through both.
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  int Nmax=atoi(argv[1]); static int D[4000],E[4000];
  int mxFree=0,mxOne=0,mxBoth=0,mxThru=0,mxTot=0;
  for(int N=3;N<=Nmax;N++) for(int Lw=3*N-1;Lw<=3*N;Lw++)
  for(int d=1;d<=N;d++) for(int e=1;e<=N;e++){ if(e==d) continue;
    for(int A=0;A< 6*N + d*e; A++){
      int lo=A+1,hi=A+Lw,hp=0,hq=0,cnt=0,c=0;
      for(int z=lo;z<=hi;z++){D[z-lo]=(z%d==0);E[z-lo]=(z%e==0); hp+=D[z-lo]; hq+=E[z-lo]; cnt+=D[z-lo]||E[z-lo]; c+=D[z-lo]&&E[z-lo];}
      if(cnt!=13||hp<7||hq>hp) continue;
      int sh=hp*100+hq*10+c; if(sh!=861&&sh!=850&&sh!=760) continue;
      int ng=0,offc[200],o0[200],o1[200];
      int fr=0;
      for(int g=(N+2)/3;g<=N;g++){
        int k=0,o[3];
        for(int z=((lo+g-1)/g)*g; z<=hi; z+=g){ if(!(D[z-lo]||E[z-lo])){ if(k<2)o[k]=z; k++; if(k>2)break;} }
        if(k>2) continue; if(k==0){fr++;continue;}
        offc[ng]=k;o0[ng]=o[0];o1[ng]=k>1?o[1]:-1;ng++;
      }
      if(fr>mxFree) {mxFree=fr;}
      int pts[400],np=0;
      for(int i=0;i<ng;i++){ int a[2]={o0[i],o1[i]}; for(int j=0;j<offc[i];j++){int f=0;for(int t=0;t<np;t++) if(pts[t]==a[j]) f=1; if(!f) pts[np++]=a[j];}}
      for(int s=0;s<np;s++){ int one=0; for(int i=0;i<ng;i++) if(offc[i]==1&&o0[i]==pts[s]) one++; if(one>mxOne){mxOne=one; printf("one-y max %d: N=%d L=%d d=%d e=%d A=%d y=%d\n",one,N,Lw,d,e,A,pts[s]);}
        for(int t=s+1;t<np;t++){ int both=0,thru=0; for(int i=0;i<ng;i++){ if(offc[i]==2&&((o0[i]==pts[s]&&o1[i]==pts[t])||(o0[i]==pts[t]&&o1[i]==pts[s]))) both++; if(offc[i]==1&&(o0[i]==pts[s]||o0[i]==pts[t])) thru++; }
          thru+=both; if(both>mxBoth)mxBoth=both; if(thru>mxThru){mxThru=thru;} if(thru+fr>mxTot) mxTot=thru+fr; }
      }
    }
  }
  printf("max free=%d oneY=%d both=%d thru(Y)=%d total=%d\n",mxFree,mxOne,mxBoth,mxThru,mxTot);
}
