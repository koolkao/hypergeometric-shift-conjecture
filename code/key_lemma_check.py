#!/usr/bin/env python3
"""Exhaustive exact check of the Key Lemma and of the endpoint theorem for small N.

Key Lemma.  0 <= M' < M <= N, 0 <= u <= v <= n, P_M(u) > 0, P_M(u) >= P_M(v+1)  (P_M(n+1) := 0)
            ==>  P_M([u,v]) >= P_M'([u+1, v+1])        (the right side is cut to [0,n]).
Theorem.    M' < M, I' = [a',b'] P_M'-maximizing, I = [a,b] P_M-maximizing, and
            max mass of a (|I|-1)-set at M  <  P_M'(I')   (so that some alpha makes I alpha-optimal
            and I' level-alpha)   ==>  a >= a' - 1   and (dually) b' <= b + 1 in the mirrored roles.
Integers only: w_M(x) = C(M,x) C(N-M,n-x) share the denominator C(N,n)."""
import sys
from math import comb
from shift_bruteforce import windows
def run(N):
    kl = th = 0
    for n in range(1, N + 1):
        W = [[comb(M, x) * comb(N - M, n - x) if 0 <= n - x <= N - M else 0 for x in range(n + 1)] + [0] for M in range(N + 1)]
        pre = []
        for M in range(N + 1):
            p = [0]
            for x in range(n + 1): p.append(p[-1] + W[M][x])
            p.append(p[-1]); pre.append(p)           # pre[M][j] = mass of [0, j-1], valid up to j = n+2
        for M in range(1, N + 1):
            for u in range(n + 1):
                if W[M][u] == 0: continue
                for v in range(u, n + 1):
                    if W[M][u] >= W[M][v + 1]:
                        lhs = pre[M][v + 1] - pre[M][u]
                        for M1 in range(M):
                            kl += 1
                            assert lhs >= pre[M1][v + 2] - pre[M1][u + 1], ('KEY LEMMA FAILS', N, n, M1, M, u, v)
        wins = []
        for M in range(N + 1):
            t = windows(N, n, M); L = []
            for k, (S, c1, c2, ca) in enumerate(t, start=1):
                prev = t[k - 2][0] if k >= 2 else 0
                for c in {c1, c2}: L.append((c, c + k - 1, S, prev))
            wins.append(L)
        for M1 in range(N + 1):
            for M in range(M1 + 1, N + 1):
                for (a1, b1, S1, prev1) in wins[M1]:
                    for (a, b, S, prev) in wins[M]:
                        # exists alpha with I alpha-optimal at M and I' level-alpha at M':  prev < q <= min(S, S1)
                        if prev < min(S, S1):
                            th += 1
                            assert a >= a1 - 1, ('THEOREM (a) FAILS', N, n, M1, M, a1, b1, a, b)
                        # exists alpha with I' alpha-optimal at M' and I level-alpha at M
                        if prev1 < min(S, S1):
                            th += 1
                            assert b1 <= b + 1, ('THEOREM (b) FAILS', N, n, M1, M, a1, b1, a, b)
    print('N', N, 'key-lemma instances', kl, 'theorem instances', th, 'all OK', flush=True)
for N in range(int(sys.argv[1]), int(sys.argv[2]) + 1): run(N)
