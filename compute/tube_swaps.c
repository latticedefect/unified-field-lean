/* Swaps in a tube: SU(2), Wilson weight exp(-beta S), S = sum (1 - Re tr P / 2), on l x l x M x M with one unit of flux
   through the short square and, with k = 1, a second unit through the long one.  Prints the mean action.
   log(Z_crossed / Z_one) falls at the rate <S>_crossed - <S>_one in beta, and is 0 at beta = 0.
   Usage: tube_swaps l M beta k seconds seed
   2026-12-30, M = 8, n = artanh(Z_crossed / Z_one), growth = 4 n(2l) / n(l), errors on the logarithm 0.2 to 0.3:
     beta          2.4    2.6    2.8    3.0    3.2
     l = 2 to 4     -     1.9    0.8    0.5    0.3
     l = 3 to 6    2.9    2.5    2.2    2.0    1.7      a gain is a growth above 1 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <time.h>
typedef struct { double a, b, c, d; } Q;
static uint64_t s0, s1;
static inline double U01(void){ uint64_t x=s0,y=s1; s0=y; x^=x<<23; s1=x^y^(x>>17)^(y>>26); return ((s1+y)>>11)*(1.0/9007199254740992.0)+1e-300; }
static inline Q mul(Q p, Q q){ Q r={p.a*q.a-p.b*q.b-p.c*q.c-p.d*q.d, p.a*q.b+p.b*q.a+p.c*q.d-p.d*q.c, p.a*q.c-p.b*q.d+p.c*q.a+p.d*q.b, p.a*q.d+p.b*q.c-p.c*q.b+p.d*q.a}; return r; }
static inline Q dag(Q p){ Q r={p.a,-p.b,-p.c,-p.d}; return r; }
int main(int n, char **v){
  int l=atoi(v[1]), M=atoi(v[2]); double beta=atof(v[3]); int k=atoi(v[4]); double secs=atof(v[5]); s0=88172645463325252ULL+7919ULL*atoi(v[6]); s1=362436069ULL*(atoi(v[6])+1);
  int D[4]={l,l,M,M}, V=l*l*M*M; int (*up)[4]=malloc(V*sizeof *up), (*dn)[4]=malloc(V*sizeof *dn); signed char (*sg)[4][4]=malloc(V*sizeof *sg); Q (*u)[4]=malloc(V*sizeof *u);
  for(int i=0;i<50;i++) U01();
  for(int s=0;s<V;s++){ int x[4],t=s; for(int m=3;m>=0;m--){x[m]=t%D[m]; t/=D[m];}
    for(int m=0;m<4;m++){ int y[4]={x[0],x[1],x[2],x[3]}; y[m]=(x[m]+1)%D[m]; up[s][m]=((y[0]*D[1]+y[1])*D[2]+y[2])*D[3]+y[3]; y[m]=(x[m]+D[m]-1)%D[m]; dn[s][m]=((y[0]*D[1]+y[1])*D[2]+y[2])*D[3]+y[3]; Q o={1,0,0,0}; u[s][m]=o; }
    for(int a=0;a<4;a++)for(int b=0;b<4;b++) sg[s][a][b]=1;
    if(x[0]==0&&x[1]==0) sg[s][0][1]=sg[s][1][0]=-1;
    if(k&&x[2]==0&&x[3]==0) sg[s][2][3]=sg[s][3][2]=-1; }
  clock_t t0=clock(); double sum=0,sum2=0,blk=0; long nb=0,nin=0,it=0; const int B=200;
  while(1){
    double el=(double)(clock()-t0)/CLOCKS_PER_SEC; if(el>secs) break;
    int or_=it%4; /* one heat bath, three over-relaxations */
    for(int m=0;m<4;m++) for(int s=0;s<V;s++){
      Q A={0,0,0,0};
      for(int w=0;w<4;w++) if(w!=m){
        Q t1=mul(mul(u[up[s][m]][w],dag(u[up[s][w]][m])),dag(u[s][w])); double g=sg[s][m][w]; A.a+=g*t1.a;A.b+=g*t1.b;A.c+=g*t1.c;A.d+=g*t1.d;
        int z=dn[s][w]; Q t2=mul(mul(dag(u[up[z][m]][w]),dag(u[z][m])),u[z][w]); g=sg[z][m][w]; A.a+=g*t2.a;A.b+=g*t2.b;A.c+=g*t2.c;A.d+=g*t2.d; }
      double r=sqrt(A.a*A.a+A.b*A.b+A.c*A.c+A.d*A.d); Q W={A.a/r,A.b/r,A.c/r,A.d/r}; Q N;
      if(or_){ Q P=mul(u[s][m],W); N=mul(dag(P),dag(W)); }
      else { double K=beta*r,a0; while(1){ double c=cos(2*M_PI*U01()); double x=-(log(U01())+c*c*log(U01()))/K; double q=U01(); if(x<2&&q*q<=1-x/2){a0=1-x;break;} }
        double z=2*U01()-1,ph=2*M_PI*U01(),R=sqrt(fmax(0,1-a0*a0)),h=sqrt(1-z*z); Q X={a0,R*h*cos(ph),R*h*sin(ph),R*z}; N=mul(X,dag(W)); }
      double nn=1/sqrt(N.a*N.a+N.b*N.b+N.c*N.c+N.d*N.d); N.a*=nn;N.b*=nn;N.c*=nn;N.d*=nn; u[s][m]=N; }
    it++;
    if(el>0.08*secs && it%2==0){ double S=0; for(int s=0;s<V;s++)for(int a=0;a<4;a++)for(int b=a+1;b<4;b++){ Q P=mul(mul(u[s][a],u[up[s][a]][b]),dag(mul(u[s][b],u[up[s][b]][a]))); S+=1-sg[s][a][b]*P.a; }
      blk+=S; if(++nin==B){ blk/=B; sum+=blk; sum2+=blk*blk; nb++; blk=0; nin=0; } } }
  double mean=sum/nb; printf("%d %d %.3f %d %.5f %.5f %ld\n",l,M,beta,k,mean,sqrt(fmax(0,sum2/nb-mean*mean)/(nb-1)),it); return 0; }
