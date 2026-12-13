#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int L,M,Rr,PRINT; long CAP;
typedef struct{int n;int i[13];int j[13];int lc,rc;} Row;
Row rows[13][2000];int nrows[13];
int sufL[14],sufR[14],minL[14],minR[14];
long cnt=0,nodes=0;Row* chosen[13];
int compatible(Row*a,Row*b){for(int x=0;x<a->n;x++)for(int y=0;y<b->n;y++)if(a->i[x]>=b->i[y]&&a->j[x]>=b->j[y])return 0;return 1;}
// triples lists
typedef struct{int i,t,j;} Trip;
int matching_ok(int upto){
 // collect left-only and right-only from chosen[0..upto]
 Trip left[30],right[30];int nl=0,nr=0;
 for(int k=0;k<=upto;k++){Row*row=chosen[k];int t=L+k;
  for(int x=0;x<row->n;x++){int i=row->i[x],j=row->j[x];
   if(i<L&&j<L+M)left[nl++]=(Trip){i,t,j};
   if(i>=L&&j>=L+M)right[nr++]=(Trip){i,t,j};}}
 // right must match distinct left with left.t<=right.i && left.j<=right.t, and not s>=3 impossible extra terms:
 // if match is s=2 type (left.t==right.i && left.j==right.t) ok; else s>=3 requires left.i>=1 && right.j<=11 && miss budgets>=2
 int matchL[30];for(int a=0;a<nl;a++)matchL[a]=-1;
 // Kuhn
 for(int r=0;r<nr;r++){
  int seen[30]={0};
  // iterative DFS recursion via function would need globals; use simple augmenting path BFS/DFS recursive lambda not possible: implement recursive helper with stack? Use recursion through a helper function defined as nested not allowed.
  // We'll do standard DFS with explicit recursion using a function pointer hack: implement iterative search for augmenting path in bipartite graph
  // Build adjacency on fly in DFS recursion simulated:
  int parentR[30];int parentL[30];for(int a=0;a<nr;a++)parentR[a]=-2;for(int a=0;a<nl;a++)parentL[a]=-2;
  int queue[30],qh=0,qt=0;queue[qt++]=r;parentR[r]=-1;int foundL=-1;
  while(qh<qt&&foundL<0){int rr=queue[qh++];
   for(int a=0;a<nl;a++){if(parentL[a]!=-2)continue;
    Trip *lf=&left[a],*rt=&right[rr];
    int s2=(lf->t==rt->i&&lf->j==rt->t);
    int gen=(lf->t<=rt->i&&lf->j<=rt->t);
    if(!gen)continue;
    if(!s2&&(lf->i==0||rt->j==12||L*M-14<2||M*Rr-14<2))continue;
    parentL[a]=rr;
    if(matchL[a]<0){foundL=a;break;}
    else{int rr2=matchL[a];if(parentR[rr2]==-2){parentR[rr2]=a;queue[qt++]=rr2;}}
   }}
  if(foundL<0)return 0;
  int a=foundL;while(a>=0){int rr=parentL[a];int nextA=(parentR[rr]>=0?parentR[rr]:-1);matchL[a]=rr;a=nextA;}
 }
 return 1;
}
void rec(int k,int sl,int sr){
 nodes++;if(cnt>CAP)return;
 if(k==M){if(sl==14&&sr==14&&matching_ok(M-1)){cnt++;
   if(PRINT){for(int a=0;a<M;a++){for(int x=0;x<chosen[a]->n;x++)printf("%d,%d,%d;",chosen[a]->i[x],L+a,chosen[a]->j[x]);printf("|");}printf("\n");}}
  return;}
 if(sl+minL[k]>14||sr+minR[k]>14||sl+sufL[k]<14||sr+sufR[k]<14)return;
 for(int idx=0;idx<nrows[k];idx++){Row*row=&rows[k][idx];
  if(sl+row->lc>14||sr+row->rc>14)continue;
  if(sl+row->lc+minL[k+1]>14||sr+row->rc+minR[k+1]>14)continue;
  if(sl+row->lc+sufL[k+1]<14||sr+row->rc+sufR[k+1]<14)continue;
  int ok=1;for(int a=0;a<k;a++)if(!compatible(chosen[a],row)){ok=0;break;}
  if(!ok)continue;
  chosen[k]=row;
  // matching check only if row has right-only
  int hasR=0;for(int x=0;x<row->n;x++)if(row->i[x]>=L&&row->j[x]>=L+M)hasR=1;
  if(!hasR||matching_ok(k))rec(k+1,sl+row->lc,sr+row->rc);
  if(cnt>CAP)return;}
}
int main(int argc,char**argv){
 L=atoi(argv[1]);M=atoi(argv[2]);Rr=atoi(argv[3]);CAP=atol(argv[4]);PRINT=argc>5?atoi(argv[5]):0;
 int lcmin=14-(M-1)*L;if(lcmin<0)lcmin=0;int rcmin=14-(M-1)*Rr;if(rcmin<0)rcmin=0;
 for(int k=0;k<M;k++){int t=L+k;int cntR=0;
  for(int imask=0;imask<(1<<t);imask++){int I[13],n=0,lc=0;for(int i=0;i<t;i++)if(imask>>i&1){I[n++]=i;if(i<L)lc++;}
   if(lc<lcmin||n>12-t)continue;
   for(int jmask=0;jmask<(1<<(12-t));jmask++){int J[13],nn=0,rc=0;for(int j=t+1;j<13;j++)if(jmask>>(j-t-1)&1){J[nn++]=j;if(j>=L+M)rc++;}
    if(nn!=n||rc<rcmin)continue;Row row;row.n=n;row.lc=lc;row.rc=rc;int bad=0;
    for(int x=0;x<n;x++){row.i[x]=I[x];row.j[x]=J[n-1-x];if(I[x]>=L&&J[n-1-x]<L+M)bad=1;}
    if(!bad)rows[k][cntR++]=row;}}
  nrows[k]=cntR;}
 sufL[M]=sufR[M]=minL[M]=minR[M]=0;
 for(int k=M-1;k>=0;k--){int mxL=0,mxR=0,mnL=99,mnR=99;
  for(int i=0;i<nrows[k];i++){if(rows[k][i].lc>mxL)mxL=rows[k][i].lc;if(rows[k][i].rc>mxR)mxR=rows[k][i].rc;if(rows[k][i].lc<mnL)mnL=rows[k][i].lc;if(rows[k][i].rc<mnR)mnR=rows[k][i].rc;}
  sufL[k]=sufL[k+1]+mxL;sufR[k]=sufR[k+1]+mxR;minL[k]=minL[k+1]+mnL;minR[k]=minR[k+1]+mnR;}
 rec(0,0,0);
 fprintf(stderr,"genchain %d %d %d leaves %ld nodes %ld\n",L,M,Rr,cnt,nodes);return 0;}
