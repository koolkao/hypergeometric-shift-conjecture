#!/usr/bin/env python3
"""Summarize results/search_{odd,even}.txt: contiguous range of N done, total alpha-cells, and for each variant
the maximum shift and the number of cells with a shift."""
import glob, os, re
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results')
rows = {}
for fn in glob.glob(os.path.join(R, 'search_*.txt')):
    for l in open(fn):
        if l.startswith('N ') and l.endswith('\n'): rows[int(l.split()[1])] = l
Ns = sorted(rows); top = 0
while top + 1 in rows: top += 1
cells = sum(int(re.search(r'cells (\d+)', rows[N]).group(1)) for N in range(1, top + 1))
print('N done: 1..%d contiguous (%d lines in all); (N, n) pairs: %d; alpha-cells: %d' % (top, len(Ns), top * (top + 1) // 2, cells))
for v in ('alg/half', 'alg/full', 'any/half', 'any/full', 'impl'):
    mx = 0; cnt = 0; first = None
    for N in range(1, top + 1):
        m = re.search(re.escape(v) + r' max (\d+) cells>=1 (\d+)', rows[N])
        mx = max(mx, int(m.group(1))); cnt += int(m.group(2))
        if first is None and int(m.group(1)) >= 1: first = N
    print('  %-9s max shift %d; cells with a shift %d; smallest N with a shift %s' % (v, mx, cnt, first))
viol = sum(1 for fn in glob.glob(os.path.join(R, 'violations_*.txt')) for l in open(fn) if 'VIOLATION' in l)
print('VIOLATION lines:', viol)
