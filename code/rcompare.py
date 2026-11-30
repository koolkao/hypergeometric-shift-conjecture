#!/usr/bin/env python3
"""Compare rcheck.R output with the exact implementation: AMO tables must agree on [0,N]; AO must agree
with Theorem 3.1 applied on [0, floor(N/2)] for M < N/2 (the R code then reflects and treats M = N/2 separately)."""
import sys
from fractions import Fraction
from amo_exact import amo, thm31
tot = bad = mx = nshift = 0
for line in sys.stdin:
    h, tl, tu, sl, su = [p.split() for p in line.split('|')]
    N, n, alpha = int(h[0]), int(h[1]), Fraction(h[2])
    iv = amo(N, n, alpha); adj, sh = thm31(iv[:N // 2 + 1])
    tot += 1
    ok = [int(float(x)) for x in tl] == [i[0] for i in iv] and [int(float(x)) for x in tu] == [i[1] for i in iv]
    top = (N + 1) // 2          # M = 0 .. ceil(N/2)-1
    ok = ok and [int(float(x)) for x in sl[:top]] == [i[0] for i in adj[:top]] and [int(float(x)) for x in su[:top]] == [i[1] for i in adj[:top]]
    m = max(abs(s) for s in sh); mx = max(mx, m); nshift += m >= 1
    if not ok: bad += 1; print('MISMATCH', N, n, alpha)
print('cases', tot, 'mismatches', bad, 'max shift', mx, 'cases with a shift', nshift)
