\\ rank_fibers.gp: ellrank (2-descent via the 2-isogeny) on fibers u = m/n of a Z/8 family r = N/D (torsion-record search,
\\ intake/raw/plans_2026-12-26/torsion_record/NOTES.md). Reads "fam m n" lines; prints m/n, rank bounds, points found, torsion.
fams = Map();
mapput(fams, "cd", [Pol([5,0,-210,0,605]), Pol([1,0,278,0,121])]);
mapput(fams, "ab", [Pol([-215969,252832,-111168,21760,-1600]), Pol([172929,-216360,100900,-20800,1600])]);
mapput(fams, "bcp", [Pol([-4345,-6240,-3174,-672,-49]), Pol([889,1104,838,336,49])]);
fiber(f, m, n) =
{
  my(P = mapget(fams, f), N = subst(P[1], x, m/n)*n^4, D = subst(P[2], x, m/n)*n^4, A, B);
  A = 2*(N^4 + 2*N^2*D^2 - D^4); B = (N^2 - D^2)^4;
  ellinit([0, A, 0, B, 0]);
}
run(f, m, n) =
{
  my(E = ellminimalmodel(fiber(f, m, n)), t0 = getabstime(), r, tor);
  tor = elltors(E)[2];
  r = ellrank(E, 2);
  printf("%s %d/%d  torsion %s  rank in [%d, %d]  points %d  %.1fs  log10|disc| %d\n", f, m, n, tor, r[1], r[2], #r[4], (getabstime()-t0)/1000., floor(log(abs(E.disc))/log(10)));
}
