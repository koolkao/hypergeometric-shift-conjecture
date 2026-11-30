#!/usr/bin/env python3
"""Definition-based exhaustive check of the Bartroff-Lorden-Wang shift conjecture.

Exact integer arithmetic only.  For fixed (N, n) put w_M(x) = C(M,x) C(N-M,n-x), T = C(N,n),
so P_M(x) = w_M(x)/T.  For each M and each size k, the P_M-maximizing sets of size k that are
intervals are the windows [c, c+k-1] inside the support with maximal sum S_M(k) (Definition 3.1
and Proposition 3.1 of the paper).  For a level 1-alpha, the alpha max optimal intervals at M
are the maximal windows of the least size k with S_M(k) >= (1-alpha) T.

Everything depends on alpha only through q = (1-alpha) T relative to the finitely many values
S_M(k); on each cell (q_j, q_{j+1}] of consecutive distinct values the answer is constant, so it
is enough to evaluate at q = each distinct value S_M(k) (q = T covers the top cell, alpha -> 0+).

Variants reported (max over all alpha cells):
  alg/half : Algorithm 1 tie-breaking, M in [0, floor(N/2)]   (the paper's own use, eq. (6))
  alg/full : Algorithm 1 output on [0, N] (reflected for M > N/2, as printed)
  any/half : worst case over ALL alpha max optimal interval collections, M in [0, floor(N/2)]
  any/full : same on [0, N]
"""
import sys
from math import comb

def windows(N, n, M):
    """Return list over k=1..K of (S, cmin, cmax, calg): max window sum, the least and greatest
    left endpoints of maximal windows of size k, and Algorithm 1's left endpoint."""
    lo, hi = max(0, M + n - N), min(n, M)
    w = {x: comb(M, x) * comb(N - M, n - x) for x in range(lo, hi + 1)}
    # brute force over windows
    out = []
    K = hi - lo + 1
    pre = [0]
    for x in range(lo, hi + 1):
        pre.append(pre[-1] + w[x])
    for k in range(1, K + 1):
        best, cs = -1, []
        for c in range(lo, hi - k + 2):
            s = pre[c - lo + k] - pre[c - lo]
            if s > best:
                best, cs = s, [c]
            elif s == best:
                cs.append(c)
        out.append([best, min(cs), max(cs), None])
    # Algorithm 1 path (start at floor((n+1)(M+1)/(N+2)); on a tie PD == PC move C left)
    C = D = ((n + 1) * (M + 1)) // (N + 2)
    assert lo <= C <= hi
    P = w[C]
    out[0][3] = C
    assert P == out[0][0] and out[0][1] <= C <= out[0][2]
    while D - C + 1 < K:
        PC = w[C - 1] if C > lo else 0
        PD = w[D + 1] if D < hi else 0
        if PD > PC:
            D += 1; P += PD
        else:
            C -= 1; P += PC
        k = D - C + 1
        assert P == out[k - 1][0] and out[k - 1][1] <= C <= out[k - 1][2], (N, n, M, k)
        out[k - 1][3] = C
    return out

def check(N, n):
    """Return (cells, {variant: (max shift, number of cells with shift >= 1)})."""
    half = N // 2
    tab = {M: windows(N, n, M) for M in range(0, half + 1)}
    qs = sorted({row[0] for M in tab for row in tab[M]})
    names = ('alg/half', 'alg/full', 'any/half', 'any/full', 'impl')
    mx = {k: 0 for k in names}; cnt = {k: 0 for k in names}
    viol = []
    ptr = {M: 0 for M in tab}
    for q in qs:
        amin = [0] * (N + 1); amax = [0] * (N + 1); bmin = [0] * (N + 1); bmax = [0] * (N + 1)
        aalg = [0] * (N + 1); balg = [0] * (N + 1)
        for M in range(0, half + 1):
            while tab[M][ptr[M]][0] < q:
                ptr[M] += 1
            k = ptr[M] + 1
            S, c1, c2, ca = tab[M][ptr[M]]
            amin[M], amax[M], bmin[M], bmax[M] = c1, c2, c1 + k - 1, c2 + k - 1
            aalg[M], balg[M] = ca, ca + k - 1
        for M in range(0, half + 1):       # reflect: [a_{N-M}, b_{N-M}] = [n-b_M, n-a_M]
            R = N - M
            if R == M:
                continue                   # as in the authors' R code: M = N/2 keeps its own interval
            amin[R], amax[R] = n - bmax[M], n - bmin[M]
            bmin[R], bmax[R] = n - amax[M], n - amin[M]
            aalg[R], balg[R] = n - balg[M], n - aalg[M]
        sh = {}
        for name, top, Lo, Hi, BLo, BHi in (('alg/half', half, aalg, aalg, balg, balg),
                                            ('any/half', half, amin, amax, bmin, bmax),
                                            ('alg/full', N, aalg, aalg, balg, balg),
                                            ('any/full', N, amin, amax, bmin, bmax)):
            # Theorem 3.1: shift_a(M) = max_{M'<=M} a_{M'} - a_M, shift_b(M) = b_M - min_{M'>=M} b_{M'};
            # worst case over tie choices: greatest a before M against least a at M (and dually for b).
            d = 0
            for M in range(1, top + 1):
                d = max(d, max(Hi[:M]) - Lo[M])
            for M in range(0, top):
                d = max(d, BHi[M] - min(BLo[M + 1:]))
            sh[name] = d
        # impl: the two sequential passes of the authors' R function AO()
        d = 0; l1 = aalg[0]; bs = [balg[0]]
        for M in range(1, half + 1):
            if aalg[M] < l1:
                d = max(d, l1 - aalg[M]); bs.append(balg[M] + l1 - aalg[M])
            else:
                l1 = aalg[M]; bs.append(balg[M])
        u1 = bs[half]
        for M in range(half - 1, -1, -1):
            if bs[M] > u1:
                d = max(d, bs[M] - u1)
            else:
                u1 = bs[M]
        sh['impl'] = d
        for k in names:
            mx[k] = max(mx[k], sh[k]); cnt[k] += sh[k] >= 1
            if sh[k] >= 2:
                viol.append((k, N, n, q, sh[k]))
    return len(qs), mx, cnt, viol

if __name__ == '__main__':
    N0, N1 = int(sys.argv[1]), int(sys.argv[2])
    names = ('alg/half', 'alg/full', 'any/half', 'any/full', 'impl')
    for N in range(N0, N1 + 1):
        cells = 0; mx = {k: 0 for k in names}; cnt = {k: 0 for k in names}
        for n in range(1, N + 1):
            c, m, ct, viol = check(N, n)
            cells += c
            for k in names:
                mx[k] = max(mx[k], m[k]); cnt[k] += ct[k]
            for v in viol:
                print('VIOLATION', v, flush=True)
        print('N %d cells %d' % (N, cells) + ''.join(' | %s max %d cells>=1 %d' % (k, mx[k], cnt[k]) for k in names), flush=True)
