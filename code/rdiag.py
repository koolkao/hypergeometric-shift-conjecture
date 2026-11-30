#!/usr/bin/env python3
"""Classify every difference between the R package's AMO() table (floating point) and exact Algorithm 1.
  tie       same size, same exact mass: an exact tie PD == PC that floating point resolved the other way
            (both intervals are alpha max optimal)
  boundary  the exact interval has mass exactly 1 - alpha, and floating point summed to just below it,
            so R took one more point (R's interval is then not size-optimal)
  other     anything else (none expected)
Also recomputes the Theorem 3.1 shifts on R's own tables (half range and full range)."""
import sys
from fractions import Fraction
from math import comb
from collections import Counter
from amo_exact import amo, thm31
kinds = Counter(); rows = 0; rmax = 0
for line in sys.stdin:
    h, tl, tu, sl, su = [p.split() for p in line.split('|')]
    N, n, alpha = int(h[0]), int(h[1]), Fraction(h[2]); T = comb(N, n); rows += 1
    iv = amo(N, n, alpha)
    R = list(zip([int(float(x)) for x in tl], [int(float(x)) for x in tu]))
    for top in (N // 2 + 1, N + 1):
        try: rmax = max(rmax, max(abs(s) for s in thm31(R[:top])[1]))
        except AssertionError: kinds['R table: Ma and Mb not disjoint'] += 1
    for M in range(N // 2 + 1):
        if R[M] == iv[M]: continue
        w = lambda x: comb(M, x) * comb(N - M, n - x) if 0 <= x <= M and 0 <= n - x <= N - M else 0
        mr = sum(w(x) for x in range(R[M][0], R[M][1] + 1)); me = sum(w(x) for x in range(iv[M][0], iv[M][1] + 1))
        if R[M][1] - R[M][0] == iv[M][1] - iv[M][0] and mr == me: kinds['tie'] += 1
        elif Fraction(me, T) == 1 - alpha and R[M][1] - R[M][0] == iv[M][1] - iv[M][0] + 1: kinds['boundary'] += 1
        else: kinds['other'] += 1; print('OTHER', N, n, alpha, M, R[M], iv[M])
print('rows', rows, 'differences by kind', dict(kinds), '| max Theorem 3.1 shift on the R tables', rmax)
