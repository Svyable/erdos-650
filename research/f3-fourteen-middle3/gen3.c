#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// Improved generalised enumerator: exact s=2/s=3 menu adjacency.
// s>=4 excluded by rectangle missing budget (see README): E-missing>=9 or
// F-missing>=8, exceeding every remaining profile's budget.
// s=2: left (i,t0,t1), right (t0,t1,j).  s=3: left (i,t0,t1), right (t1,t2,j),
// with extra left term (i>=1), extra right term (j<=11), and rectangle budgets
// indeg(t0)+indeg(t1)+indeg(t2) <= 3l-4, outdeg sum <= 3r-3.
int L,M,Rr,T,PRINT,ALIGNED; long CAP;
typedef struct{int n;int i[13];int j[13];int lc,rc;} Row;
Row rows[13][4000];int nrows[13];
int sufL[14],sufR[14],minL[14],minR[14];
long cnt=0,nodes=0;Row* chosen[13];
int bestJ[13]; // max j among chosen triples with i>=index, -1 if none

typedef struct{int i,t,j;} Trip;
int adj_ok(Trip*lf,Trip*rt,int *is3){
  if(lf->t==rt->i && lf->j==rt->t){*is3=0;return 1;}
  if(lf->j==rt->i && lf->i>=1 && rt->j<=11){*is3=1;return 1;}
  return 0;
}
// partial matching: every right-only so far matched to distinct earlier left-only
int matching_ok(int upto){
  Trip left[30],right[30];int nl=0,nr=0;
  for(int k=0;k<=upto;k++){Row*row=chosen[k];int t=L+k;
    for(int x=0;x<row->n;x++){int i=row->i[x],j=row->j[x];
      if(i<L&&j<L+M)left[nl++]=(Trip){i,t,j};
      if(i>=L&&j>=L+M)right[nr++]=(Trip){i,t,j};}}
  if(nr>nl)return 0;
  int Eset[13][13]={0},Fset[13][13]={0};
  for(int k=0;k<=upto;k++){Row*row=chosen[k];int t=L+k;
    for(int x=0;x<row->n;x++){int i=row->i[x],j=row->j[x];
      if(i<L)Eset[i][t]=1;
      if(j>=L+M)Fset[t][j]=1;}}
  int matchL[30];for(int a=0;a<nl;a++)matchL[a]=-1;
  for(int r=0;r<nr;r++){
    int parentR[30],parentL[30];
    for(int a=0;a<nr;a++)parentR[a]=-2;
    for(int a=0;a<nl;a++)parentL[a]=-2;
    int queue[30],qh=0,qt=0;queue[qt++]=r;parentR[r]=-1;int foundL=-1;
    while(qh<qt&&foundL<0){int rr=queue[qh++];
      for(int a=0;a<nl;a++){if(parentL[a]!=-2)continue;
        int is3; if(!adj_ok(&left[a],&right[rr],&is3))continue;
        // s3 rectangle budget partial: indeg/outdeg of t0,t1 already known
        // (rows <= right row chosen; t2 = right.t is current or earlier row)
        if(is3){
          int t0=left[a].t,t1=left[a].j,t2=right[rr].t;
          // translated missing-cell test (E cols t0,t1,t2 and F rows
          // t0,t1,t2 are final once the right row t2 is chosen)
          int okl=0,okr=0;
          for(int ip=0;ip<left[a].i;ip++)
            if(!(Eset[ip][t0]&&Eset[left[a].i][t1])&&!(Eset[ip][t1]&&Eset[left[a].i][t2]))okl=1;
          for(int jp=right[rr].j+1;jp<13;jp++)
            if(!(Fset[t0][right[rr].j]&&Fset[t1][jp])&&!(Fset[t1][right[rr].j]&&Fset[t2][jp]))okr=1;
          if(!okl||!okr)continue;
          int si=0,so=0;
          // rows for t0,t1,t2 are chosen (t2<=L+upto); if t2 row not yet
          // chosen this right triple would not exist, so all known.
          si=chosen[t0-L]->lc+chosen[t1-L]->lc+chosen[t2-L]->lc;
          so=chosen[t0-L]->rc+chosen[t1-L]->rc+chosen[t2-L]->rc;
          if(si>3*L-4||so>3*Rr-3)continue;
        }
        parentL[a]=rr;
        if(matchL[a]<0){foundL=a;break;}
        else{int rr2=matchL[a];if(parentR[rr2]==-2){parentR[rr2]=a;queue[qt++]=rr2;}}
      }}
    if(foundL<0)return 0;
    int a=foundL;while(a>=0){int rr=parentL[a];int nextA=(parentR[rr]>=0?parentR[rr]:-1);matchL[a]=rr;a=nextA;}
  }
  // at leaf, counts must balance: nl==nr enforced by caller via sl/sr? check here if upto==M-1
  if(upto==M-1 && nl!=nr)return 0;
  return 1;
}
void rec(int k,int sl,int sr){
  nodes++;if(cnt>CAP)return;
  if(k==M){if(sl==T&&sr==T&&matching_ok(M-1)){cnt++;
    if(PRINT){for(int a=0;a<M;a++){for(int x=0;x<chosen[a]->n;x++)printf("%d,%d,%d;",chosen[a]->i[x],L+a,chosen[a]->j[x]);printf("|");}printf("\n");}}
   return;}
  if(sl+minL[k]>T||sr+minR[k]>T||sl+sufL[k]<T||sr+sufR[k]<T)return;
  for(int idx=0;idx<nrows[k];idx++){Row*row=&rows[k][idx];
    if(sl+row->lc>T||sr+row->rc>T)continue;
    if(sl+row->lc+minL[k+1]>T||sr+row->rc+minR[k+1]>T)continue;
    if(sl+row->lc+sufL[k+1]<T||sr+row->rc+sufR[k+1]<T)continue;
    int ok=1;
    for(int x=0;x<row->n;x++)if(bestJ[row->i[x]]>=row->j[x]){ok=0;break;}
    if(!ok)continue;
    // left-only in this row needs a possible future partner row:
    // s2 partner row = j (must be >t, in M), s3 partner row >j.
    // If t is last middle row, left-only impossible (j<=t would contradict j>t).
    chosen[k]=row;
    int hasR=0;for(int x=0;x<row->n;x++)if(row->i[x]>=L&&row->j[x]>=L+M)hasR=1;
    if(!hasR||matching_ok(k)){
      int saved[13];memcpy(saved,bestJ,sizeof bestJ);
      for(int x=0;x<row->n;x++)for(int i2=0;i2<=row->i[x];i2++)
        if(row->j[x]>bestJ[i2])bestJ[i2]=row->j[x];
      rec(k+1,sl+row->lc,sr+row->rc);
      memcpy(bestJ,saved,sizeof bestJ);
    }
    if(cnt>CAP)return;}
}
int main(int argc,char**argv){
  L=atoi(argv[1]);M=atoi(argv[2]);Rr=atoi(argv[3]);T=atoi(argv[4]);CAP=atol(argv[5]);PRINT=argc>6?atoi(argv[6]):0;ALIGNED=argc>7?atoi(argv[7]):0;
  int lcmin=T-(M-1)*L;if(lcmin<0)lcmin=0;int rcmin=T-(M-1)*Rr;if(rcmin<0)rcmin=0;
  for(int k=0;k<M;k++){int t=L+k;int cntR=0;
    for(int imask=0;imask<(1<<t);imask++){int I[13],n=0,lc=0;for(int i=0;i<t;i++)if(imask>>i&1){I[n++]=i;if(i<L)lc++;}
      if(lc<lcmin||n>12-t)continue;
      for(int jmask=0;jmask<(1<<(12-t));jmask++){int J[13],nn=0,rc=0;for(int j=t+1;j<13;j++)if(jmask>>(j-t-1)&1){J[nn++]=j;if(j>=L+M)rc++;}
        if(nn!=n||rc<rcmin)continue;Row row;row.n=n;row.lc=lc;row.rc=rc;int bad=0;
        for(int x=0;x<n;x++){row.i[x]=I[x];row.j[x]=J[n-1-x];if(I[x]>=L&&J[n-1-x]<L+M)bad=1;}
        if(ALIGNED&&t==9){for(int x=0;x<n;x++)if(I[x]<4)bad=1;}
        if(!bad)rows[k][cntR++]=row;}}
    nrows[k]=cntR;fprintf(stderr,"row %d t=%d nrows=%d\n",k,t,cntR);}
  sufL[M]=sufR[M]=minL[M]=minR[M]=0;
  for(int k=M-1;k>=0;k--){int mxL=0,mxR=0,mnL=99,mnR=99;
    for(int i=0;i<nrows[k];i++){if(rows[k][i].lc>mxL)mxL=rows[k][i].lc;if(rows[k][i].rc>mxR)mxR=rows[k][i].rc;if(rows[k][i].lc<mnL)mnL=rows[k][i].lc;if(rows[k][i].rc<mnR)mnR=rows[k][i].rc;}
    sufL[k]=sufL[k+1]+mxL;sufR[k]=sufR[k+1]+mxR;minL[k]=minL[k+1]+mnL;minR[k]=minR[k+1]+mnR;}
  for(int i=0;i<13;i++)bestJ[i]=-1;
  rec(0,0,0);
  fprintf(stderr,"gen3 %d %d %d T=%d leaves %ld nodes %ld\n",L,M,Rr,T,cnt,nodes);return 0;}
