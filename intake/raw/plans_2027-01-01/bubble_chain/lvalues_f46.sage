pari.set_real_precision(60)
L = pari('lfunetaquo([1,2;2,2;3,2;6,2])')
print("conductor/weight check:", pari('lfunparams(lfunetaquo([1,2;2,2;3,2;6,2]))'))
L2 = pari('lfun(lfunetaquo([1,2;2,2;3,2;6,2]),2)')
L4 = pari('lfun(lfunetaquo([1,2;2,2;3,2;6,2]),4)')
print("L(f,2) =", L2); print("L(f,4) =", L4)
q = PowerSeriesRing(QQ,'q').gen()
def eta_q(m, N): 
    return prod(1 - q**(m*n) for n in range(1, N//m + 2))
N=40
f = q*(eta_q(1,N)*eta_q(2,N)*eta_q(3,N)*eta_q(6,N))**2 + O(q**N)
print("f =", f)
M = ModularForms(Gamma0(6),4).cuspidal_subspace(); print("dim S4(Gamma0(6)) =", M.dimension()); print(M.basis()[0])
