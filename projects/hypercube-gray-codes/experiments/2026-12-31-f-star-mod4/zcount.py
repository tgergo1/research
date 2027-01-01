import random, sys
from collections import Counter
def rank(rows):
    b = []
    for x in rows:
        for y in b: x = min(x, x ^ y)
        if x: b.append(x)
    return len(b)
r = int(sys.argv[1]); K = 2 * r + 1; random.seed(int(sys.argv[2]))
st = Counter()
for t in range(int(sys.argv[3])):
    basis = []
    while len(basis) < r:
        c = random.getrandbits(K)
        if bin(c).count('1') % 2: continue
        if any(bin(c & b).count('1') % 2 for b in basis): continue
        if rank(basis + [c]) > len(basis): basis.append(c)
    code = {0}
    for x in basis: code |= {c ^ x for c in code}
    minimal = [c for c in code if c and bin(c).count('1') == r + 1 and not any(d and d != c and d & ~c == 0 for d in code)]
    for u in range(K):
        for v in range(u + 1, K):
            z = sum(1 for c in minimal if not (c >> u & 1) and not (c >> v & 1))
            st[z] += 1
print(r, sorted(st.items()))
