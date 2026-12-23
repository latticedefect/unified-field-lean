# the Queen's ergosurface/horizon formulas on the tree's hole M = lam/4, a = sqrt(q)/2, by quadrature of K dA
import numpy as np
from math import sqrt,pi,log,tanh
def surf(A,kind,n=400001,eps=1e-4):
    t=np.linspace(eps,pi-eps,n)
    if kind=='ergo':
        x=1+np.sqrt(1-A*A*np.cos(t)**2); E=2*x/(x-1)**2; G=2*np.sin(t)**2*(x+A*A*np.sin(t)**2)
    else:
        x=1+sqrt(1-A*A); E=x*x+A*A*np.cos(t)**2; G=np.sin(t)**2*(2*x+2*x*A*A*np.sin(t)**2/E)
    f=np.sqrt(G); d=np.gradient(f,t,edge_order=2); fr=d/np.sqrt(E)
    K_dA=-np.gradient(fr,t,edge_order=2)
    embed=np.min(E-d*d)      # their (43): embeds iff >= 0
    return 2*pi*np.trapezoid(K_dA,t), embed
phi=(1+sqrt(5))/2
print('  q      A        T_S/4pi   (q-1)/(q+1) tanh(log q/2)  T_H/4pi  min(E-f\'^2) horizon / ergo')
for q in (2,3,5,7,11,phi**3):
    lam=q+1; A=2*sqrt(q)/lam
    a,e1=surf(A,'ergo'); b,e2=surf(A,'hor')
    print(f'{q:7.4f} {A:.6f} {a/4/pi:.6f}  {(q-1)/(q+1):.6f}  {tanh(log(q)/2):.6f}   {b/4/pi:.6f}  {e2:+.2e} / {e1:+.2e}')
print('general eigenvalue q=2, lam=2.9:', surf(2*sqrt(2)/2.9,'ergo')[0]/4/pi, sqrt(2.9**2-8)/2.9)
print('A for q=3 minus sqrt3/2:',2*sqrt(3)/4-sqrt(3)/2,'  A at q=phi^3 minus phi^-1/2:',2*phi**1.5/(phi**3+1)-phi**-.5)
