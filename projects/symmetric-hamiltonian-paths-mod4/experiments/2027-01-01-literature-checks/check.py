"""Checks for the literature comparison of 2027-01-01 (see README.md and ../../background.md)."""
import itertools
import random
from fractions import Fraction

# Part 1: the short derivation of R1 (background.md)
random.seed(1)
def rank(rows):
    rows=list(rows); r=0
    while rows:
        p=rows.pop()
        if p:
            r+=1; l=p&-p
            rows=[x^p if x&l else x for x in rows]
    return r
def hampaths(A,verts,u,v,order=None):
    # count of Hamiltonian paths u->v on verts (order=(a,b): a before b), DP on subsets
    idx={x:i for i,x in enumerate(verts)}; full=(1<<len(verts))-1
    cur={(1<<idx[u],u):1}
    for _ in range(len(verts)-1):
        nx={}
        for (S,x),c in cur.items():
            for y in verts:
                b=1<<idx[y]
                if A[x][y] and not S&b and (y!=v or S|b==full):
                    if order and y==order[1] and not S>>idx[order[0]]&1: continue
                    nx[(S|b,y)]=nx.get((S|b,y),0)+c
        cur=nx
    return cur.get((full,v),0)
def hamcyc(M):
    n=len(M); full=(1<<n)-1; cur={(1,0):1}
    for _ in range(n-1):
        nx={}
        for (S,x),c in cur.items():
            for y in range(1,n):
                if M[x][y] and not S>>y&1:
                    nx[(S|1<<y,y)]=nx.get((S|1<<y,y),0)+c
        cur=nx
    return sum(c for (S,x),c in cur.items() if M[x][0])
stats={}
for trial in range(4000):
    f=random.choice([2,3,4]); m=random.choice([2,3] if f<4 else [2,2,3]); K=f+2*m
    tau=list(range(f))
    for i in range(m): tau+= [f+2*i+1,f+2*i]
    p=random.choice([.3,.5,.7,.9])
    A=[[0]*K for _ in range(K)]
    if trial%2:   # low rank, tau-invariant: sum of c c^T + (tau c)(tau c)^T, loops kept on the diagonal
        D=[[0]*K for _ in range(K)]
        for _ in range(random.choice([1,2])):
            c=[random.random()<.6 for _ in range(K)]
            d=[c[tau[i]] for i in range(K)]
            if random.random()<.4:
                c=[c[min(i,tau[i])] for i in range(K)]; vs=[(c,c)]
            else: vs=[(c,c),(d,d)] if random.random()<.5 else [(c,d),(d,c)]
            for s,t in vs:
                for i in range(K):
                    for j in range(K): D[i][j]^=int(s[i] and t[j])
        for i in range(K):
            for j in range(K):
                if i!=j: A[i][j]=D[i][j]
        diag=[D[i][i] for i in range(K)]
    else:
        for i in range(K):
            for j in range(i):
                e=int(random.random()<p)
                for x,y in((i,j),(tau[i],tau[j])): A[x][y]=A[y][x]=e
        diag=[0]*K
        for i in range(K): diag[i]=diag[tau[i]]=random.randint(0,1)
    u,v,a,b=0,1,f,f+1
    M=[[A[i][j] if i!=j else diag[i] for j in range(K)] for i in range(K)]
    V=list(range(K)); W=[x for x in V if x not in(u,v,a,b)]
    rows=W+[a,b,u]; cols=W+[v,a,b]   # column v is glued to row a, a to b, b to u
    G=[[M[r][c] for c in cols] for r in rows]
    N=hampaths(A,V,u,v,(a,b)); H=hampaths(A,V,u,v)
    assert H==2*N
    h=hamcyc(G)
    F=[x for x in V if x<f]
    left=0
    if m==2:
        c=f+2; left=hampaths(A,F,u,v)*(A[a][c]+A[a][c+1])
    assert (N-h-left)%2==0,(f,m,N,h,left)
    rk=rank([sum(M[i][j]<<j for j in range(K)) for i in range(K)])
    low=2*rk+1<K
    if low: assert h%2==0 and left%2==0 and H%4==0
    k=(m,low); s=stats.setdefault(k,[0,0,0]); s[0]+=1; s[1]+=H>0; s[2]+=left%2
print("(moved pairs, 2rank+1<K): [cases, Ham>0, leftover odd]",stats)

# Part 2: Lemma II.3.2.9 of arXiv:1710.01783 in path form, and its modulo 4 consequence
random.seed(5)
def inv(M):
    n=len(M); A=[r[:]+[int(i==j) for j in range(n)] for i,r in enumerate(M)]
    for i in range(n):
        p=next((r for r in range(i,n) if A[r][i]),None)
        if p is None: return None
        A[i],A[p]=A[p],A[i]
        for r in range(n):
            if r!=i and A[r][i]: A[r]=[x^y for x,y in zip(A[r],A[i])]
    return [r[n:] for r in A]
def mul(X,Y): return [[sum(x&y for x,y in zip(r,c))&1 for c in zip(*Y)] for r in X]
def pivot(M,Y):
    K=len(M); R=[x for x in range(K) if x not in Y]
    I=inv([[M[i][j] for j in Y] for i in Y])
    if I is None: return None
    B=[[M[i][j] for j in R] for i in Y]; C=mul(I,B); D=mul([list(c) for c in zip(*B)],C)
    P=[[0]*K for _ in range(K)]
    for i,x in enumerate(Y):
        for j,y in enumerate(Y): P[x][y]=I[i][j]
        for j,y in enumerate(R): P[x][y]=P[y][x]=C[i][j]
    for i,x in enumerate(R):
        for j,y in enumerate(R): P[x][y]=M[x][y]^D[i][j]
    return P
n1=n2=diff=0
for t in range(3000):
    f=random.choice([2,3,4]);m=random.choice([2,3]);K=f+2*m
    tau=list(range(f))
    for i in range(m): tau+=[f+2*i+1,f+2*i]
    M=[[0]*K for _ in range(K)]
    for i in range(K):
        for j in range(i+1):
            e=int(random.random()<.6)
            for x,y in((i,j),(tau[i],tau[j])): M[x][y]=M[y][x]=e
    u,v,a,b=0,1,f,f+1; V=list(range(K))
    off=lambda M:[[M[i][j]*(i!=j) for j in V] for i in V]
    # any Y in W for the plain parity
    Y=[x for x in V[2:] if random.random()<.5]
    P=pivot(M,Y) if Y else None
    if P:
        n1+=1; assert (hampaths(off(M),V,u,v)-hampaths(off(P),V,u,v))%2==0
    # tau-invariant Y avoiding one pair a,b: mod 4
    Y=[x for x in V[2:f] if random.random()<.6]
    for i in range(1,m):
        if random.random()<.7: Y+=[f+2*i,f+2*i+1]
    P=pivot(M,Y) if Y else None
    if P:
        n2+=1; h,g=hampaths(off(M),V,u,v),hampaths(off(P),V,u,v); diff+=h!=g
        assert all(P[tau[i]][tau[j]]==P[i][j] for i in V for j in V)
        d=(h-g)%4
        if m>=3: assert d==0
print("parity checks",n1,"mod 4 checks",n2,"of which counts differ",diff)

# Part 3: the identity of Lemma 15.7 (a) and the matching count behind it
random.seed(2)
def det(M):
    M=[[Fraction(x) for x in r] for r in M]; n=len(M); d=Fraction(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]),None)
        if p is None: return 0
        if p!=i: M[i],M[p]=M[p],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            q=M[r][i]/M[i][i]
            for c in range(i,n): M[r][c]-=q*M[i][c]
    return int(d)
def ncm(pts):
    if not pts: yield []; return
    for k in range(1,len(pts),2):
        for x in ncm(pts[1:k]):
            for y in ncm(pts[k+1:]): yield [(pts[0],pts[k])]+x+y
for k in range(1,6):
    E=range(2*k); ms=list(ncm(list(E)))
    assert all(sum(all((a in J)!=(b in J) for a,b in m) for J in map(set,itertools.combinations(E,k)))==2**k for m in ms)
    assert all((a-b)%2 for m in ms for a,b in m)
    for _ in range(20):
        N=[[random.randint(-3,3) for _ in E] for _ in range(k)]
        p=lambda J:det([[r[j] for j in J] for r in N])
        s=sum(p(J)*p([j for j in E if j not in J]) for J in itertools.combinations(E,k))
        o=p([j for j in E if j%2==0])*p([j for j in E if j%2])
        assert s==2**k*o,(k,s,o)
print("15.7(a): sum p_J p_J^c = +2^k p_even p_odd for k=1..5, 20 random matrices each; matching counts ok")
