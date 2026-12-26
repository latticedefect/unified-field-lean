\\ sieve_family.gp: the rank-17 elliptic fibration of X_1152 (ICARM #4239's commentary), shared by the rank33 sieve tools.
\\   y^2 + (L x + B) y = x (x + D)(x + E),  B = pE + qD + pq(L - p - q),  so a1 = L, a2 = D+E, a3 = B, a4 = D E, a6 = 0.
\\ At T = a/b the fiber is the integral model with a_i(a,b) = b^(2i) a_i(a/b), homogeneous of degree 2i.

fam_L = 466548*T^2 - 828066*T + 32416;
fam_p = -478380*T^2 - 1076788*T + 103008;
fam_q = 82612*T^2 - 180205*T + 81622;
fam_D = -26666192028*T^4 - 91335649060*T^3 + 11566653808*T^2 + 239872553168*T - 53374213248;
fam_E = -47423161625*T^4 + 118525002574*T^3 - 104259187849*T^2 + 76235905664*T - 24372268764;
fam_B = fam_p*fam_E + fam_q*fam_D + fam_p*fam_q*(fam_L - fam_p - fam_q);
fam_ai = [fam_L, fam_D + fam_E, fam_B, fam_D*fam_E, 0];   \\ a1, a2, a3, a4, a6 in Z[T]
fam_wt = [2, 4, 6, 8, 12];                                 \\ homogeneous degree of a_i

\\ homogenize f in Z[T] to degree d at (a, b)
fam_hom(f, d, a, b) = my(s = 0); if (f == 0, return(0)); for (k = 0, poldegree(f), s += polcoef(f, k) * a^k * b^(d - k)); s;

\\ the integral model of the fiber at T = a/b (b may be 0: the fiber at infinity)
fam_fiber(a, b) = vector(5, i, fam_hom(fam_ai[i], fam_wt[i], a, b));

\\ the fiber as an ell over Q (minimal model), or 0 if singular
fam_ell(a, b) = my(v = fam_fiber(a, b), E); iferr(E = ellinit(v), err, return(0)); if (E.disc == 0, return(0)); ellminimalmodel(E);

\\ discriminant of the generic fiber, as a polynomial in T, and its factorization over Q
fam_disc() = ellinit(fam_ai).disc;
