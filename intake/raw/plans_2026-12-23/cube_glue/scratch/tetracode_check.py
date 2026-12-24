# Quick test: the 240 roots of E8 (doubled coordinates) sorted by their charges in the four copies of A2 of RH.ColourGlue.colourRoot.
import itertools, collections
R = [v for v in itertools.product((-2, 0, 2), repeat=8) if sum(x*x for x in v) == 8 and sum(v) % 4 == 0] + [v for v in itertools.product((-1, 1), repeat=8) if sum(v) % 4 == 0]
A = [((2,-2,0,0,0,0,0,0),(0,2,-2,0,0,0,0,0)), ((0,0,0,2,-2,0,0,0),(0,0,0,0,2,-2,0,0)), ((-1,-1,-1,-1,-1,-1,1,1),(0,0,0,0,0,0,-2,-2)), ((-1,-1,-1,1,1,1,1,-1),(0,0,0,0,0,0,-2,2))]
d = lambda a, b: sum(x*y for x, y in zip(a, b)) // 4
W = collections.Counter(tuple((d(v, p) - d(v, q)) % 3 for p, q in A) for v in R)
T = {(a, b, (a+b) % 3, (a+2*b) % 3) for a in range(3) for b in range(3)}
print("roots", len(R), " words that occur", len(W), " all in the tetracode", set(W) == T)
for w, n in sorted(W.items()): print(w, n)
