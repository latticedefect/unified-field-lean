import mpmath as mp
mp.mp.dps = 45
M151 = mp.quad(lambda t: mp.besseli(0,t)*mp.besselk(0,t)**5*t, [0,0.5,1,2,4,8,16,mp.inf])
M153 = mp.quad(lambda t: mp.besseli(0,t)*mp.besselk(0,t)**5*t**3, [0,0.5,1,2,4,8,16,mp.inf])
L2 = mp.mpf('0.509710423366722309863368085879542196325028445096669173703910')
L4 = mp.mpf('0.860649272702797484978351722301148692354943899355243963509432')
print("M(1,5,1)          =", M151)
print("pi^2 L(f,2)/2     =", mp.pi**2*L2/2)
print("difference        =", M151 - mp.pi**2*L2/2)
B3_M = 16*M151/(mp.sqrt(3)*mp.pi); B3_L = 8*mp.sqrt(3)*mp.pi/3*L2
print("B3 from M         =", B3_M); print("B3 from L(f,2)    =", B3_L)
print("M(1,5,3)          =", M153)
