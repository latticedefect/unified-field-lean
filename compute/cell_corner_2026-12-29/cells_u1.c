// compact U(1)^c lattice gauge theory: lattice 0 = hypercubic (squares), 1 = D4 (triangles); glue 0: one copy, sum cos th; 1: three copies glued at rest, cos a + cos b + cos c + cos(a+b+c)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static uint64_t s[2]; static inline uint64_t rot(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline double rnd(){uint64_t a=s[0],b=s[1],r=a+b;b^=a;s[0]=rot(a,24)^b^(b<<16);s[1]=rot(b,37);return (r>>11)*0x1.0p-53;}
int L,lat,glue,C,ns,nd,np,pl; int vec[24][4],inv[24]; int *idx,*pc;
static int id(int*x){int k=0;for(int i=0;i<4;i++)k=k*L+((x[i]%L)+L)%L;return idx[k];}
int main(int c,char**v){lat=atoi(v[1]);glue=atoi(v[2]);L=atoi(v[3]);double b0=atof(v[4]),b1=atof(v[5]);int nb=atoi(v[6]);int th=atoi(v[7]),me=atoi(v[8]);s[0]=atoi(v[9])*7919+1;s[1]=88172645463325252ULL;for(int i=0;i<50;i++)rnd();
 C=glue?3:1; int V=L*L*L*L; idx=malloc(V*sizeof(int)); int (*pos)[4]=malloc(V*sizeof(*pos)); ns=0;
 for(int k=0;k<V;k++){int x[4],q=k;for(int i=3;i>=0;i--){x[i]=q%L;q/=L;}if(lat==1&&((x[0]+x[1]+x[2]+x[3])&1)){idx[k]=-1;continue;}idx[k]=ns;memcpy(pos[ns],x,16);ns++;}
 nd=0; if(lat==0){for(int i=0;i<4;i++){memset(vec[nd],0,16);vec[nd][i]=1;nd++;}}
 else for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int e=1;e>=-1;e-=2){memset(vec[nd],0,16);vec[nd][i]=1;vec[nd][j]=e;nd++;}
 int nl=ns*nd; pl=lat?3:4; int maxp=ns*(lat?32:6); int *P=malloc(maxp*pl*sizeof(int)); signed char*G=malloc(maxp*pl); np=0;
 #define LINK(x,d) (id(x)*nd+(d))
 if(lat==0){for(int n=0;n<ns;n++)for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){int a[4],b[4];memcpy(a,pos[n],16);memcpy(b,pos[n],16);a[i]++;b[j]++;int*q=P+4*np;signed char*g=G+4*np;q[0]=n*nd+i;g[0]=1;q[1]=LINK(a,j);g[1]=1;q[2]=LINK(b,i);g[2]=-1;q[3]=n*nd+j;g[3]=-1;np++;}}
 else {int all[24][4],dd[24],sg[24];for(int d=0;d<12;d++)for(int t=0;t<2;t++){int k=2*d+t;for(int i=0;i<4;i++)all[k][i]=t?-vec[d][i]:vec[d][i];dd[k]=d;sg[k]=t?-1:1;}
  for(int n=0;n<ns;n++)for(int a=0;a<24;a++)for(int b=0;b<24;b++){int w[4],k=-1;for(int i=0;i<4;i++)w[i]=-all[a][i]-all[b][i];for(int z=0;z<24;z++)if(!memcmp(w,all[z],16))k=z;if(k<0)continue;
   int x1[4],x2[4];for(int i=0;i<4;i++){x1[i]=pos[n][i]+all[a][i];x2[i]=x1[i]+all[b][i];} int m0=n,m1=id(x1),m2=id(x2); if(!(m0<m1&&m0<m2&&m1<m2)&&!(m0<m1&&m0<m2&&m1>m2))continue; if(m1>m2)continue;
   int ds[3]={a,b,k};int st[3][4];memcpy(st[0],pos[n],16);memcpy(st[1],x1,16);memcpy(st[2],x2,16);int*q=P+3*np;signed char*g=G+3*np;for(int e=0;e<3;e++){int dk=ds[e];int y[4];if(sg[dk]>0)memcpy(y,st[e],16);else for(int i=0;i<4;i++)y[i]=st[e][i]+all[dk][i];q[e]=LINK(y,dd[dk]);g[e]=sg[dk];}np++;}}
 int per=np*pl/nl; int*LP=malloc(nl*per*sizeof(int));int*LK=malloc(nl*per*sizeof(int));int*cn=calloc(nl,sizeof(int));for(int p=0;p<np;p++)for(int e=0;e<pl;e++){int l=P[p*pl+e];LP[l*per+cn[l]]=p;LK[l*per+cn[l]]=G[p*pl+e];cn[l]++;}
 if(atoi(v[9])==1&&nb>0)fprintf(stderr,"lat %d sites %d plaquettes/site %.2f per link %d\n",lat,ns,(double)np/ns,per);
 double*A=calloc(np*C,sizeof(double)); int st0=c>10?atoi(v[10]):0;
 if(st0){double*U=calloc(nl*C,sizeof(double));for(int l=0;l<nl;l++){int n=l/nd;if(st0==1||pos[n][0]<L/2)for(int h=0;h<C;h++)U[l*C+h]=2*M_PI*rnd();}
  for(int p=0;p<np;p++)for(int h=0;h<C;h++){double a=0;for(int e=0;e<pl;e++)a+=G[p*pl+e]*U[P[p*pl+e]*C+h];A[p*C+h]=a;}free(U);}
 double (*sp)[6]=calloc(np,sizeof(*sp)); // flux of each unit field F_ij through each plaquette
 {int w=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,w++){if(lat==0){for(int p=0;p<np;p++)sp[p][w]=(p%6==w)?1:0;}
   else for(int p=0;p<np;p++){int d0=P[3*p]%nd,d1=P[3*p+1]%nd;double a[4],b[4];for(int k=0;k<4;k++){a[k]=G[3*p]*vec[d0][k];b[k]=G[3*p+1]*vec[d1][k];}sp[p][w]=(a[i]*b[j]-a[j]*b[i])/2;}}}
 double Vol=ns*(lat?2.0:1.0);
 double step=1.0; int NT=2; 
 for(int ib=0;ib<nb;ib++){double be=nb>1?b0+(b1-b0)*ib/(nb-1):b0;double E=0,E2=0,H=0,H2[6]={0};long acc=0,tot=0;
  for(int sw=0;sw<th+me;sw++){
   for(int l=0;l<nl;l++)for(int h=0;h<C;h++){double d=(2*rnd()-1)*step,dS=0;for(int e=0;e<per;e++){int p=LP[l*per+e];double g=LK[l*per+e]*d,*a=A+p*C;dS+=cos(a[h]+g)-cos(a[h]);if(C==3){double t=a[0]+a[1]+a[2];dS+=cos(t+g)-cos(t);}}
    tot++; if(dS>=0||rnd()<exp(be*dS)){acc++;for(int e=0;e<per;e++)A[LP[l*per+e]*C+h]+=LK[l*per+e]*d;}}
   if(sw<th){if(sw%20==19){double r=(double)acc/tot;step*=r>0.5?1.1:0.9;if(step>M_PI)step=M_PI;acc=tot=0;}}
   else{double e=0;for(int p=0;p<np;p++){double*a=A+p*C;for(int h=0;h<C;h++)e+=cos(a[h]);if(C==3)e+=cos(a[0]+a[1]+a[2]);}e/=np*(C==3?4:1);E+=e;E2+=e*e;
    double sn[6]={0},cs=0;for(int p=0;p<np;p++){double*a=A+p*C;double S=0,K=0;for(int h=0;h<C;h++){S+=sin(a[h]);K+=cos(a[h]);}if(C==3){double t=a[0]+a[1]+a[2];S+=3*sin(t);K+=9*cos(t);}for(int w=0;w<6;w++){sn[w]+=sp[p][w]*S;cs+=sp[p][w]*sp[p][w]*K;}}
    H+=cs/6;for(int w=0;w<6;w++)H2[w]+=sn[w]*sn[w];}}
  E/=me;E2/=me;double hh=0;for(int w=0;w<6;w++)hh+=H2[w]/me/6;double ier=(be*H/me-be*be*hh)/Vol;printf("%.5f E %.5f chi %.2f 1/e2_far %.4f 1/alpha_far %.2f\n",be,E,(E2-E*E)*np*(C==3?16:1),ier,4*M_PI*ier);}
}
