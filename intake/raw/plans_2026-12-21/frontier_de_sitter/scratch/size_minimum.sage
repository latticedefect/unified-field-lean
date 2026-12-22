# Quick test (not a receipt): sizes the finite certificate for the positive minimum of (4.15).
# Units: lengths over 2 pi, so q = 1 and the Casimir density is (945/pi^6) * sum |b_j|^-11.
import numpy as np, itertools, sys
np.set_printoptions(linewidth=170, precision=4, suppress=False)
pi_ = float(pi); c0 = 945/pi_**6
P = np.array([1.68236e6, 8276.37, 185.307, 122.617, 1243.52, 93.2368, 196.492])/(2*pi_)
n1 = n2 = 2/3; g = 79966.
def terms(l, dw, R):
    x,y,u,v,f,w,z = l
    ju = np.arange(int(R/u)+2)+.5; jv = np.arange(int(R/v)+2)+.5; jz = np.arange(int(R/z)+2)+.5; js = np.arange(int(R/w)+2)+.5
    out = []
    A,B,C = np.meshgrid((u*ju)**2,(v*jv)**2,(z*jz)**2, indexing='ij'); A=A.ravel();B=B.ravel();C=C.ravel()
    for s in js:
        for k in range(-6,7):
            t = s + k
            if t - .5 != int(t-.5): continue
            T = f*(t-5/6*s) + dw*w*s; Sg = w*s
            Q = A+B+C+T*T+Sg*Sg; m = Q<=R*R
            if m.any(): out.append(np.stack([A[m],B[m],0*A[m]+T*T,0*A[m]+Sg*Sg,C[m],0*A[m]+T*Sg,Q[m]],1))
    return np.concatenate(out)
def moments(l,dw,R):
    t = terms(l,dw,R); Q=t[:,6]; F=16*c0*Q**-5.5; w=t[:,:5]/Q[:,None]; h=t[:,5]/Q
    W=np.concatenate([w,h[:,None]],1)
    return len(Q), F.sum(), (F[:,None]*W).sum(0), np.einsum('i,ij,ik->jk',F,W,W)
# variables z = (X,Y,U,V,F,W,Z ; eta), dw = (dw0+eta) e^{F-W}
e = np.eye(8); X,Y,U,V,F_,W_,Z,H = e
sig = X+Y+U+V+F_+W_+Z; beta = -(U+V+F_+Z)
def data(l,dw,R):
    x,y,u,v,f,w,z = l
    N,S,M1,M2 = moments(l,dw,R)
    a0=4*f/(x*y); l0=8/(u*v*f*z)
    cs = dict(wall=2/(3*z*(x*u)**2), r1=(n1/(x*v*w*z))**2/4, r2=(n2/(y*u*w*z))**2/4, r3=(g/(x*y*f*z))**2/4)
    K1=a0*a0/4; K6=l0*l0/4; De=l0/a0-1
    mb = M1[:5]/S
    ell = -11*(mb@np.stack([U,V,F_,W_,Z])) - sig            # centring form
    ell = np.round(ell,2)
    G = dict(wall=-Z-2*X-2*U-sig-ell, r1=-2*(X+V+W_+Z)-sig-ell, r2=-2*(Y+U+W_+Z)-sig-ell, r3=-2*(X+Y+F_+Z)-sig-ell)
    G1=2*beta-sig-ell; G6=2*beta+2*F_-2*W_-sig-ell; s=2*F_+U+V+Z-X-Y
    a=np.stack([-11*b-sig-ell for b in (U,V,F_,W_,Z)])
    v0=sum(cs.values())+K1*De**2+K6*dw**2-S
    lin=np.zeros(8); q=np.zeros((8,8))
    for k in cs: lin+=cs[k]*G[k]; q+=cs[k]/2*np.outer(G[k],G[k])
    sym=lambda p,r_: (np.outer(p,r_)+np.outer(r_,p))/2
    lin+=K1*(-2*De*s+De**2*G1); q+=K1*(np.outer(s,s)-2*De*sym(s,G1))
    lin+=K6*(2*dw*H+dw**2*G6); q+=K6*(np.outer(H,H)+2*dw*sym(H,G6))
    n=np.concatenate([a,[-11*H]])                          # linear forms paired with the weights (w,h)
    lin-=M1@n
    q-= (13/22)*n.T@M2@n - (1/11)*np.einsum('i,ij,ik->jk',M1[:5],a,a) + 2*M1[5]*sym(H,a[2])
    lin+=v0*ell; q-=v0/2*np.outer(ell,ell)
    return dict(N=N,S=S,M1=M1,M2=M2,v0=v0,lin=lin,q=q,ell=ell,G=G,cs=cs,G1=G1,G6=G6,s=s,a=a,K1=K1,K6=K6,De=De,vol=np.prod(l))
def tail(l,R): # bound on 16 c0 sum_{Q>R^2} Q^-5.5: kappa=2.5, doubling shells
    from math import gamma
    return c0*pi_**2.5*2.5**3/(2.5**5.5*np.exp(-2.5))/(1-1/8)*1.05/np.prod(l[2:])/R**6
if __name__=='__main__' or True:
    l=P.copy(); dw=-6.04e-4
    for it in range(4):
        d=data(l,dw,600.)
        step=-np.linalg.solve(2*d['q'],d['lin'])
        print('iter',it,'N',d['N'],'v0/S',d['v0']/d['S'],'|lin|/S',np.linalg.norm(d['lin'])/d['S'],'step',step)
        if it==0: d0=d
        l=l*np.exp(step[:7]); dw=dw+step[7]
    print('converged lengths (2 pi units)',l,'dw',dw); print('ratio to printed-1',l/P-1)
    ev,O=np.linalg.eigh(d['q']/d['S']*2); print('Hessian eigenvalues / D',ev)
    k2=128*pi_**8
    print('V/M4^4 =', d['v0']*k2*16/(2*pi_)**2/(2*pi_)**7/d['vol'])
    for R in (150.,175.,200.,225.,250.,300.):
        dd=data(l,dw,R); print('R',R,'N',dd['N'],'missing/S',1-dd['S']/d['S'],'tail bound/S',tail(l,R)/d['S'])
    import json; json.dump([float(t) for t in np.concatenate([l,[dw]])], open('centre.json','w'))
    # whitened norms
    S_=O@np.diag(1/np.sqrt(ev)); nm=lambda p: np.linalg.norm(S_.T@p)
    for k in d['G']: print(k,'c/S',d['cs'][k]/d['S'],'norm',nm(d['G'][k]))
    print('G1',nm(d['G1']),'G6',nm(d['G6']),'s',nm(d['s']),'eta',nm(H),'ell',nm(d['ell']),'a',[nm(p) for p in d['a']],'z',[nm(p) for p in e[:7]])
    print('ell',d['ell'],'mu',d['M1']/d['S'])
