\\ sieve_rescore.gp: Mestre/Nagao scores of curves from PARI ellap at every prime 3 <= p <= X, at checkpoints of X.
\\   N_p = p + 1 - a_p (a_p the L-function coefficient, so 0 or +-1 at a bad prime), the count the C tables use.
\\   S1  = sum log(N_p/p)                      (Mestre; Elkies, arXiv:0709.2908 III), every prime 3 <= p <= X
\\   S2  = sum (1 - (p-1)/N_p) log p            (Elkies-Klagsbrun), every prime 3 <= p <= X
\\   S1c, S2c: the same over CUT < p <= X       (the sieve's scores: the degenerate primes p <= 211 left out)
\\   NAG = sum -a_p log(p)/p                    (Nagao), every prime 3 <= p <= X
\\ Input (readvec of the file IN): rows [label, rank, ainvs] or [a, b] (a fiber of the X_1152 fibration, rank -1).
\\ Output: TSV on stdout, one row per curve and checkpoint: label rank X nprimes S1 S2 S1c S2c NAG.
\\ Usage: echo 'IN="file"; XS=[10^4,10^5,10^6]; CUT=211; NT=8; read("scripts/rank33/sieve_rescore.gp")' | gp -q
read("scripts/rank33/sieve_family.gp");
if (type(XS) != "t_VEC", XS = [150, 300, 1000, 3000, 10^4, 3*10^4, 10^5, 3*10^5, 10^6]);
if (type(CUT) != "t_INT", CUT = 211);
if (type(NT) != "t_INT", NT = 8);
default(nbthreads, NT);
rescore_one(r) = {
  my(lab, rk, E, out = vector(#XS), s1 = 0., s2 = 0., s1c = 0., s2c = 0., nag = 0., n = 0, k = 1, X = XS[#XS]);
  if (#r == 2, lab = Str(r[1], "/", r[2]); rk = -1; E = ellinit(fam_fiber(r[1], r[2])),
               lab = Str(r[1]); rk = r[2]; E = ellinit(r[3]));
  forprime (p = 3, X,
    while (k <= #XS && p > XS[k], out[k] = [lab, rk, XS[k], n, s1, s2, s1c, s2c, nag]; k++);
    my(a = ellap(E, p), N = p + 1 - a, w1 = log(N / p), w2 = (1 - (p - 1) / N) * log(p));
    s1 += w1; s2 += w2; nag += -a * log(p) / p; n++;
    if (p > CUT, s1c += w1; s2c += w2));
  while (k <= #XS, out[k] = [lab, rk, XS[k], n, s1, s2, s1c, s2c, nag]; k++);
  out;
}
export(rescore_one, XS, CUT, fam_fiber, fam_hom, fam_ai, fam_wt);
{
  my(L = readvec(IN), R = parapply(rescore_one, L));
  for (i = 1, #R, for (k = 1, #R[i], my(v = R[i][k]);
    printf("%s\t%d\t%d\t%d\t%.5f\t%.5f\t%.5f\t%.5f\t%.5f\n", v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9])));
}
