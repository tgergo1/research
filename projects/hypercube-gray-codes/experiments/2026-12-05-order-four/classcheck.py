# check: for each signed cycle type, the conjugacy class of one representative (by BFS with
# generators of B_n) has as many elements as there are elements of that type.
import sys, collections
sys.argv = ['x', sys.argv[1]]
sys.path.insert(0, '/home/claude/research/projects/hypercube-gray-codes/experiments/2026-12-05-order-four')
import prep4 as P
n = P.n
cnt = collections.Counter(); reps = {}
for g in P.ELEMS:
    st = P.signed_type(g); cnt[st] += 1; reps.setdefault(st, g)
# generators of B_n: transposition (0 1), n-cycle, flip of coordinate 0
gens = []
p = list(range(n)); p[0], p[1] = 1, 0; gens.append((tuple(p), 0))
gens.append((tuple((j + 1) % n for j in range(n)), 0))
gens.append((tuple(range(n)), 1))
gens = [(b, P.inv(b)) for b in gens]
bad = 0
for st, g in reps.items():
    seen = {g}; stack = [g]
    while stack:
        x = stack.pop()
        for b, bi in gens:
            y = P.comp(P.comp(b, x), bi)
            if y not in seen: seen.add(y); stack.append(y)
    if len(seen) != cnt[st] or any(P.signed_type(y) != st for y in seen): bad += 1
print(n, len(reps), "types; mismatches:", bad, "; total", sum(cnt.values()))
