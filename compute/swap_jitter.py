#!/usr/bin/env python3
"""compute/swap_jitter.py: the jitter around the steady swap against the jitter around the vacuum, on the lattice, to leading order at weak coupling.

Tom 2026-12-30: "Attack fluctuations: Compare the jitter around a swap with the jitter around the vacuum in one step".
The steady swap (RH.Clog.both): SU(2) on (Z/L)^4, the faces of the planes 01 and 23 all turned by pi/L^2 in one colour.  The colour along the flux jitters as in the
vacuum.  The other two make one charged field w_mu(x), with the quadratic form 1/2 cos f |sum x|^2 - sin f sum_{i<j} Im(conj x_i x_j) on each face, x the four links
carried to the corner; the twist's sign is taken out of the angle f, which is then pi/L^2 or 0.  In the background gauge the weight of the jitter is det(ghost)^2 / det(gluon).
  R(L) = [det(ghost)^2 / det''(gluon)] in the swap / the same in the vacuum, '' without the two levels next to zero, in the vacuum without the constant ones.
Landau levels of the continuum give R(2L)/R(L) -> 2^(11/3) = 12.70.
  2026-12-30:  L to 2L     4 to 8   6 to 12   8 to 16   12 to 24   16 to 32
               R(2L)/R(L)  24.12    15.82     14.15     13.28      13.01       powers of 2: 4.592 3.984 3.823 3.731 3.702, that is 11/3 + 9/L^2
  The two levels left out are not at zero on the grid.  They lie below it: times L^4 they are -9.01 -9.38 -9.65 -9.75 -9.84 -9.86 at L = 3 4 6 8 16 32, towards -pi^2.
  So the steady swap is a saddle of Wilson's action, not a resting place, and this is not the jitter around the cheapest swap.
  The same running was computed on 2026-12-25 for the twist on the walls of a block (LIVE_PROOF.md, section 2): 0.283 0.279 0.270, limit 0.2575 a doubling.
Floating point, not Lean.  In the background gauge the planes 01 and 23 do
not mix, so each level is a sum of one of each plane; the whole lattice is diagonalised at the sides 3 and 4 as a check.  Usage: python3 compute/swap_jitter.py"""
import sys, itertools, numpy as np

def swap(L):
    """angles of the links, as RH.Clog.both"""
    A = np.zeros((L,)*4 + (4,)); p = np.arange(L)
    for a, b in ((0, 1), (2, 3)):
        s = [1]*4; s[a] = L; A[..., b] += (np.pi/L**2*p).reshape(s)
        for v in range(L):
            i = [slice(None)]*4; i[a] = L-1; i[b] = v; A[tuple(i) + (a,)] = -np.pi/L*v
    return A

def forms(L, A):
    V = L**4; idx = np.arange(V).reshape((L,)*4); up = [np.roll(idx, -1, m).ravel() for m in range(4)]; a = A.reshape(V, 4); x = np.arange(V)
    ph = np.exp(-2j*a); G = np.zeros((V, V), complex); D = np.zeros((4*V, V), complex); H = np.zeros((4*V, 4*V), complex)
    for m in range(4):
        D[4*x + m, x] += 1; D[4*x + m, up[m]] -= ph[:, m]
    G = D.conj().T @ D; worst = 0
    for m, n in itertools.combinations(range(4), 2):
        f = a[:, m] + a[up[m], n] - a[up[n], m] - a[:, n]; f = (f + np.pi/2) % np.pi - np.pi/2; P = np.exp(-2j*f); worst = max(worst, np.abs(f - (np.pi/L**2 if (m, n) in ((0, 1), (2, 3)) else 0)).max())
        c = [np.ones(V, complex), ph[:, m], -P*ph[:, n], -P]; l = [4*x + m, 4*up[m] + n, 4*up[n] + m, 4*x + n]
        for i in range(4):
            for j in range(4):
                v = np.cos(f)*np.conj(c[i])*c[j]
                if i != j: v = v + (1j if i < j else -1j)*np.sin(f)*np.conj(c[i])*c[j]
                np.add.at(H, (l[i], l[j]), v)
    return G, H, D, worst

def plane(L):
    """one plane: the levels of the ghost (L^2) and of the two gluon components in the plane (2 L^2), background gauge"""
    V = L*L; idx = np.arange(V).reshape(L, L); up = [np.roll(idx, -1, m).ravel() for m in (0, 1)]; x = np.arange(V); a = np.zeros((L, L, 2)); p = np.arange(L)
    a[..., 1] = (np.pi/L**2*p)[:, None]; a[L-1, :, 0] = -np.pi/L*p; a = a.reshape(V, 2); ph = np.exp(-2j*a); D = np.zeros((2*V, V), complex); H = np.zeros((2*V, 2*V), complex)
    for m in (0, 1): D[2*x + m, x] += 1; D[2*x + m, up[m]] -= ph[:, m]
    f = np.pi/L**2; P = np.exp(-2j*f); c = [np.ones(V, complex), ph[:, 0], -P*ph[:, 1], np.full(V, -P)]; l = [2*x, 2*up[0] + 1, 2*up[1], 2*x + 1]
    for i in range(4):
        for j in range(4):
            v = np.cos(f)*np.conj(c[i])*c[j]
            if i != j: v = v + (1j if i < j else -1j)*np.sin(f)*np.conj(c[i])*c[j]
            np.add.at(H, (l[i], l[j]), v)
    return np.linalg.eigvalsh(D.conj().T @ D), np.linalg.eigvalsh(H + D @ D.conj().T)

def levels(L, whole=False):
    if whole:
        A = swap(L); G, H, D, worst = forms(L, A); assert worst < 1e-12 and np.abs(H @ D).max() < 1e-12
        T = H + D @ D.conj().T; return np.linalg.eigvalsh(G), np.linalg.eigvalsh((T + T.conj().T)/2)
    g, k = plane(L); return np.sort(np.add.outer(g, g).ravel()), np.sort(np.concatenate([np.add.outer(k, g).ravel()]*2))

def logR(L, whole=False):
    g, h = levels(L, whole); k = 2 - 2*np.cos(2*np.pi*np.arange(L)/L); q = np.sort(sum(np.meshgrid(k, k, k, k)).ravel())[1:]
    h = np.delete(h, np.argsort(abs(h))[:2]); assert h.min() > 0
    return 2*np.log(g).sum() - np.log(h).sum() + 2*np.log(q).sum()

if __name__ == '__main__':
    for L in (3, 4): print('L=%d: the two planes apart against the whole lattice, difference of log R %.1e' % (L, logR(L) - logR(L, True)))
    g, h = levels(16); B = 2*np.pi/16**2
    print('the two lowest gluon levels times L^4:', [(L, round(float(levels(L)[1][0])*L**4, 3)) for L in (4, 8, 16, 32)], ' -pi^2 = %.3f' % -np.pi**2)
    print('L=16, in units of the level spacing: ghosts', np.round(g[:10]/(2*B), 2), ' gluons', np.round(h[:14]/(2*B), 2))
    S = [4, 6, 8, 12, 16, 24, 32]; R = {L: logR(L) for L in S}
    for L in S:
        if 2*L in R: print('L = %2d to %2d: the jitter favours the swap by %8.3f      2^(11/3) = %.3f      power of 2: %.4f' % (L, 2*L, np.exp(R[2*L] - R[L]), 2**(11/3), (R[2*L] - R[L])/np.log(2)))
