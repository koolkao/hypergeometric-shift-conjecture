#!/usr/bin/env python3
"""Exact Algorithm 1 (alpha max optimal intervals) and Theorem 3.1 adjustment for one (N, n, alpha).
alpha is a Fraction.  Used to cross-check the authors' R package hyperMCI (functions AMO, AO)."""
import sys
from fractions import Fraction
from math import comb
def amo(N, n, alpha):
    T = comb(N, n); out = [None] * (N + 1)
    for M in range(N // 2 + 1):
        lo, hi = max(0, M + n - N), min(n, M)
        w = lambda x: comb(M, x) * comb(N - M, n - x) if lo <= x <= hi else 0
        C = D = ((n + 1) * (M + 1)) // (N + 2); P = w(C)
        while Fraction(P, T) < 1 - alpha:
            if w(D + 1) > w(C - 1): D += 1; P += w(D)
            else: C -= 1; P += w(C)
        out[M] = (C, D)
    for M in range(N // 2 + 1, N + 1):
        out[M] = (n - out[N - M][1], n - out[N - M][0])
    return out
def thm31(iv):
    """Theorem 3.1 on the given list of intervals; returns (adjusted, shifts)."""
    a = [i[0] for i in iv]; b = [i[1] for i in iv]; L = len(iv)
    abar = [max(a[:M + 1]) for M in range(L)]; bund = [min(b[M:]) for M in range(L)]
    adj = []; sh = []
    for M in range(L):
        da, db = abar[M] - a[M], b[M] - bund[M]
        assert not (da > 0 and db > 0)
        adj.append((a[M] + da - db, b[M] + da - db)); sh.append(da - db)
    return adj, sh
if __name__ == '__main__':
    N, n = int(sys.argv[1]), int(sys.argv[2]); alpha = Fraction(sys.argv[3])
    iv = amo(N, n, alpha); adj, sh = thm31(iv[:N // 2 + 1])
    for M in range(N // 2 + 1): print(M, iv[M], adj[M], sh[M])
