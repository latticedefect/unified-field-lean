N = eval(getenv("NMAX"));
t0 = getwalltime();
v = Vec(eta(x + O(x^(N+1)))^24);
\\ v[n] is tau(n-1) since eta^24 = q^0... adjust: Delta = q * prod(1-q^n)^24, so tau(n) = v[n] with eta(x) not including q^(1/24)
f = fileopen("tau.txt", "w");
forprime(p = 2, N-1, filewrite(f, Str(p, " ", v[p]*1.0 / (2.0 * p^(11/2)))));
fileclose(f);
print("done ", N, " ", getwalltime() - t0, " ms");
quit
