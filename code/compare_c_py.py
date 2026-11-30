#!/usr/bin/env python3
"""Compare the per-N lines of the C search (results/search_*.txt) with the Python brute force
(results/bruteforce_*.txt): cells, and for each variant the maximum shift and the number of cells with a shift."""
import glob, os, re
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results')
def norm(l):
    l = re.sub(r' ties \d+', '', l); l = re.sub(r' wit\(n,M\)=\(\d+,\d+\)', '', l); l = re.sub(r' \| sec \d+', '', l)
    return l.strip()
c = {}
for fn in glob.glob(os.path.join(R, 'search_*.txt')):
    for l in open(fn):
        c[int(l.split()[1])] = norm(l)
ok = bad = 0
for fn in glob.glob(os.path.join(R, 'bruteforce_*.txt')):
    for l in open(fn):
        if not l.startswith('N '): print(l); continue
        N = int(l.split()[1])
        if c.get(N) == norm(l): ok += 1
        else: bad += 1; print('MISMATCH', N)
print('N values compared', ok + bad, 'agree', ok, 'disagree', bad)
