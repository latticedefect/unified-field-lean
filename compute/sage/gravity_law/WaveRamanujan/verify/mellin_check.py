# Quick test: Mellin of besselKernel vs besselMellin = 2^(z-1) Γ((z+ν)/2) Γ((z-ν)/2), both conventions
import mpmath as mp
mp.mp.dps = 20
for nu, z in [(0.7j, 2.0), (1.3j, 2.5+0.4j), (0.2j, 3.0)]:
    K = mp.quad(lambda t: mp.besselk(nu, t) * t**(z-1), [0, 1, mp.inf])
    BM = 2**(z-1) * mp.gamma((z+nu)/2) * mp.gamma((z-nu)/2)
    print(nu, z, "int K t^(z-1) =", mp.nstr(K, 10), " besselMellin/2 =", mp.nstr(BM/2, 10), " ratio", mp.nstr(BM/K, 10))
