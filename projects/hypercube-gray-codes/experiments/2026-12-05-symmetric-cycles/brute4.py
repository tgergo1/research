# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Independent check for n=4: enumerate all Hamiltonian cycles of Q_4, compute the stabiliser
of each by brute force over all 384 automorphisms, and tabulate orbits by stabiliser order."""
import itertools
from collections import Counter
n=4; N=16
def apply(p,t,x):
    y=t
    for j in range(n):
        if x>>j&1: y^=1<<p[j]
    return y
auts=[(p,t) for p in itertools.permutations(range(n)) for t in range(N)]
cycles=set()
def dfs(path,used):
    x=path[-1]
    if len(path)==N:
        if bin(x).count('1')==1:
            e=frozenset(frozenset((path[i],path[(i+1)%N])) for i in range(N))
            cycles.add(e)
        return
    for j in range(n):
        y=x^(1<<j)
        if not used>>y&1: path.append(y); dfs(path,used|1<<y); path.pop()
dfs([0],1)
print("a(4) =",len(cycles))
stab=Counter()
for e in cycles:
    s=sum(1 for p,t in auts if frozenset(frozenset(apply(p,t,v) for v in ed) for ed in e)==e)
    stab[s]+=1
orbits={s:c*s//len(auts) for s,c in stab.items()}
print("orbits by stabiliser order:",dict(sorted(orbits.items())),"total",sum(orbits.values()))
