#!/usr/bin/env python3
"""Probe of a sufficient 'Lemma X' for the shift conjecture (exact integers).
For M' < M, every maximal window [a',b'] at M' and every maximal window [a,b] at M with a = a'-2:
  X1:  P_M([a+1,b]) >= P_M'([a',b'])        X2:  P_M([a,b-1]) >= P_M'([a',b'])
The conjecture (any/full) is equivalent to: max(P_M of the best (k-1)-window) >= P_M'([a',b']) whenever a <= a'-2.
Reports counts of pairs and failures of X1, X2, and of (X1 or X2)."""
import sys
from math import comb
from shift_bruteforce import windows
def run(N):
    tot = f1 = f2 = f12 = 0; ex = None; minratio = None
    for n in range(1, N + 1):
        tabs = []
        for M in range(N + 1):
            lo, hi = max(0, M + n - N), min(n, M)
            w = [0] * (n + 2)
            for x in range(lo, hi + 1): w[x] = comb(M, x) * comb(N - M, n - x)
            pre = [0]
            for x in range(n + 1): pre.append(pre[-1] + w[x])
            wins = []
            for k, (S, c1, c2, ca) in enumerate(windows(N, n, M), start=1):
                for c in {c1, c2}: wins.append((c, c + k - 1, S))
            tabs.append((pre, wins))
        for M1 in range(N + 1):
            pre1, wins1 = tabs[M1]
            for M in range(M1 + 1, N + 1):
                pre, wins = tabs[M]
                byleft = {}
                for (a, b, S) in wins: byleft.setdefault(a, []).append(b)
                for (a1, b1, S1) in wins1:
                    for b in byleft.get(a1 - 2, []):
                        a = a1 - 2
                        tot += 1
                        x1 = pre[b + 1] - pre[a + 1]; x2 = pre[b] - pre[a]
                        if x1 < S1: f1 += 1
                        if x2 < S1: f2 += 1
                        if x1 < S1 and x2 < S1:
                            f12 += 1; ex = ex or (N, n, M1, M, a1, b1, a, b)
    print(N, 'pairs', tot, 'X1 fails', f1, 'X2 fails', f2, 'both fail', f12, ex, flush=True)
for N in range(int(sys.argv[1]), int(sys.argv[2]) + 1): run(N)
