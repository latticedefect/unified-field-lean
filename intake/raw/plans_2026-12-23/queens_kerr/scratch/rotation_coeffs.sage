# Coefficients q with  LHS - RHS = q * (t^2 - t - 1), component by component (re, imI, imJ, imK),
# for the identities proved in Vendor/Whole/Dec23/QueensKerr/CellRotations.lean.
import json
P.<t>=QQ[]; F=P.fraction_field(); B.<i,j,k>=QuaternionAlgebra(F,t-3,3*t)
g=(t+i)/2; h=F(3)/2+(9*t+3)/10*i+(t+2)/5*k; one=B(1); m=t^2-t-1; c=h-one
gp=t/2+(6*t+7)/10*i+one*j/2+(3*t+1)/10*k
ids={'g_sq':(g*g,t*g-one),'c_sq':(c*c,c-one),'h_sq':(h*h,3*c),'gh_sq':((g*h)*(g*h),-3*one),'gp_sq':(gp*gp,t*gp-one),
 'conj':(h*g,gp*h),'triangle':(g*gp*c,-one),'hg':(h*g,t*h+3*g-3*t*one-g*h),
 'nrd_g':(g.conjugate()*g,one),'nrd_h':(h.conjugate()*h,3*one),'nrd_c':(c.conjugate()*c,one),'nrd_gp':(gp.conjugate()*gp,one),
 'nrd_gh':((g*h).conjugate()*(g*h),3*one)}
res={}
for name,(L,R) in ids.items():
    out=[]
    for a,b in zip(L.coefficient_tuple(),R.coefficient_tuple()):
        d=a-b; d=P(d.numerator())/d.denominator().constant_coefficient(); q,r=P(d).quo_rem(m); assert r==0,(name,r)
        out.append('0' if q==0 else '('+str(q).replace('^',' ^ ')+')')
    res[name]=out; print(name,out)
json.dump(res,open('rotation_coeffs.json','w'))
