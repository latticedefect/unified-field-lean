/* Bond moving, done gradually: does it make a box of the SU(2) lattice less pure?  (Monte Carlo, not a proof.)

   Lattice T x L^3. The plaquette coupling is beta (1 + 3s) where both transverse coordinates are even and beta (1 - s)
   elsewhere. s = 0 is Wilson's lattice; s = 1 is Migdal and Kadanoff's moved lattice, where halving the spacing is exact
   (RH.SameTable.moved_eq). With cost(a) = 2 log Z(a; (2a)^3) - log Z((2a)^4), as in RH.ActionBound.cost,
       d cost / ds    = beta (2 M(T = a) - M(T = 2a)),      M = sum over plaquettes of c_p tr U_p / 2,  c_p = 3 or -1,
       d cost / dbeta = 2 P(T = a) - P(T = 2a)  at s = 0,   P = sum over plaquettes of tr U_p / 2.
   Heat bath; each link is measured through its exact mean given its neighbours.

   cc -O3 -march=native -ffast-math -o /tmp/bond_move compute/bond_move.c -lm
   /tmp/bond_move T beta s sweeps seed L      prints  T beta s  M err  P err
   About 0.004 s a sweep on 8^4. Results of 2026-12-29: dag/YM_MAP.md, 8.9. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t S[4];static inline uint64_t rl(uint64_t x,int k){return(x<<k)|(x>>(64-k));}
static inline double rn(void){uint64_t r=rl(S[1]*5,7)*9,t=S[1]<<17;S[2]^=S[0];S[3]^=S[1];S[1]^=S[2];S[0]^=S[3];S[2]^=t;S[3]=rl(S[3],45);return((r>>11)+0.5)*0x1.0p-53;}
typedef struct{double a[4];}Q;
static inline Q mu(Q x,Q y){Q z;z.a[0]=x.a[0]*y.a[0]-x.a[1]*y.a[1]-x.a[2]*y.a[2]-x.a[3]*y.a[3];
z.a[1]=x.a[0]*y.a[1]+x.a[1]*y.a[0]+x.a[2]*y.a[3]-x.a[3]*y.a[2];z.a[2]=x.a[0]*y.a[2]-x.a[1]*y.a[3]+x.a[2]*y.a[0]+x.a[3]*y.a[1];
z.a[3]=x.a[0]*y.a[3]+x.a[1]*y.a[2]-x.a[2]*y.a[1]+x.a[3]*y.a[0];return z;}
static inline Q cj(Q x){x.a[1]=-x.a[1];x.a[2]=-x.a[2];x.a[3]=-x.a[3];return x;}
static int L[4],V,up[4096][4],dn[4096][4],X[4096][4];static Q U[4096][4];static double co[4096][4][4];
static Q hb(Q st){double k=sqrt(st.a[0]*st.a[0]+st.a[1]*st.a[1]+st.a[2]*st.a[2]+st.a[3]*st.a[3]);double t;
 if(k<1e-12){k=1e-12;st.a[0]=k;}
 for(;;){double u=rn();t=1+log(u+(1-u)*exp(-2*k))/k;if(rn()<sqrt(fmax(0,1-t*t)))break;}
 double r=sqrt(fmax(0,1-t*t)),c=2*rn()-1,p=2*M_PI*rn(),q=sqrt(1-c*c);Q g={{t,r*q*cos(p),r*q*sin(p),r*c}};
 for(int i=0;i<4;i++)st.a[i]/=k;return mu(g,cj(st));}
static double tb[8001];static double mk(double k){double x=k*100;int i=(int)x;if(i>=8000)return tb[8000]*80/k;x-=i;return tb[i]*(1-x)+tb[i+1]*x;}
static void mt(void){for(int i=0;i<=8000;i++){double x=i?i/100.:1e-6,r=0;for(int n=60;n>=1;n--)r=1/(2*(n+1)/x+r);tb[i]=r/x;}}
int main(int c,char**v){int T=atoi(v[1]);double b=atof(v[2]),s=atof(v[3]);int N=atoi(v[4]);uint64_t z=atoll(v[5]);
 for(int i=0;i<4;i++){z+=0x9e3779b97f4a7c15ULL;uint64_t w=z;w=(w^(w>>30))*0xbf58476d1ce4e5b9ULL;w=(w^(w>>27))*0x94d049bb133111ebULL;S[i]=w^(w>>31);}
 L[0]=T;int LL=atoi(v[6]);L[1]=L[2]=L[3]=LL;V=T*LL*LL*LL;
 for(int i=0;i<V;i++){int r=i;for(int m=0;m<4;m++){X[i][m]=r%L[m];r/=L[m];}}
 int st[4]={1,T,LL*T,LL*LL*T};
 for(int i=0;i<V;i++)for(int m=0;m<4;m++){up[i][m]=i+(X[i][m]==L[m]-1?-(L[m]-1):1)*st[m];dn[i][m]=i+(X[i][m]==0?(L[m]-1):-1)*st[m];
  Q o={{1,0,0,0}};U[i][m]=o;for(int n=0;n<4;n++)if(n!=m){int e=1;for(int k=0;k<4;k++)if(k!=m&&k!=n&&(X[i][k]&1))e=0;co[i][m][n]=e?3:-1;}}
 mt();int B=40,per=N/B;double sm=0,s2=0,tm=0,t2=0;
 for(int bl=-3;bl<B;bl++){double aM=0,aS=0;for(int it=0;it<per;it++)
  for(int m=0;m<4;m++)for(int i=0;i<V;i++){Q A={{0,0,0,0}},P=A,R=A;for(int n=0;n<4;n++)if(n!=m){int d=dn[i][n];
    Q q=mu(mu(U[up[i][m]][n],cj(U[up[i][n]][m])),cj(U[i][n])),r=mu(mu(cj(U[up[d][m]][n]),cj(U[d][m])),U[d][n]);Q*z=co[i][m][n]>0?&P:&R;Q*y=co[d][m][n]>0?&P:&R;
    for(int k=0;k<4;k++){z->a[k]+=q.a[k];y->a[k]+=r.a[k];}}
    double k2=0,x=0,y=0;for(int k=0;k<4;k++){A.a[k]=b*((1+3*s)*P.a[k]+(1-s)*R.a[k]);k2+=A.a[k]*A.a[k];x+=A.a[k]*(3*P.a[k]-R.a[k]);y+=A.a[k]*(P.a[k]+R.a[k]);}
    double g=mk(sqrt(k2));aM+=g*x;aS+=g*y;U[i][m]=hb(A);}
  if(bl>=0){aM/=4.*per;aS/=4.*per;sm+=aM;s2+=aM*aM;tm+=aS;t2+=aS*aS;}}
 sm/=B;tm/=B;s2=sqrt(fmax(0,s2/B-sm*sm)/(B-1));t2=sqrt(fmax(0,t2/B-tm*tm)/(B-1));printf("%d %g %g %.4f %.4f %.4f %.4f\n",T,b,s,sm,s2,tm,t2);}
