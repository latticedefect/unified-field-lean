# mass of kap t = pi * int kap(u) du with h' in closed form, against 4 pi hb(0)
from mpmath import mp, mpf, exp, quad, pi, linspace
mp.dps=30
c=mpf(1)/100
h=lambda v: exp(-1/(c-v)); dh=lambda v:-h(v)/(c-v)**2
for t in('.2','.5','.9'):
    t=mpf(t); print(t, pi*quad(lambda v:t*(-(4/t+v)*dh(v)-h(v)), linspace(0,mpf('.0099'),40)))
print('4 pi hb(0)',4*pi*h(0))
