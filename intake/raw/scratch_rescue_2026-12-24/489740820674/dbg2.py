import cmath, math, importlib.util, sys
spec = importlib.util.spec_from_file_location("pw", sys.argv[1]); 
src = open(sys.argv[1]).read().split("random.seed(3)")[0]
ns = {}; exec(src, ns)
logs, B2 = ns["logs"], ns["B2"]
N = 5
for g in (1, 2):
    for w in [0.3+0.4j, -0.2+0.3j, 0.1+0.5j]:
        F = -1/(N*w)
        E_F, K_F = logs(N, g, F); E_w, K_w = logs(N, g, w)
        lin = lambda x: 2j*math.pi*x*N*B2(g/N)/2
        d1 = (E_F + lin(F)) - K_w      # log E(Fw) - log K(w): should be constant
        d2 = K_F - (E_w + lin(w))      # log K(Fw) - log E(w): should be constant
        print("g=%d w=%s  logE(Fw)-logK(w)=%.5f%+.5fi   logK(Fw)-logE(w)=%.5f%+.5fi" % (g, w, d1.real, d1.imag, d2.real, d2.imag))
