"""Check both matrix weights and the antidiagonal fraction on finite Dyck paths."""
from collections import Counter


def paths(n):
    def generate(u, d, w):
        if u == d == n:
            yield w
        if u < n:
            yield from generate(u+1,d,w+"U")
        if d < u:
            yield from generate(u,d+1,w+"D")
    yield from generate(0,0,"")


def rows(n):
    peaks, areas = Counter(), Counter()
    for w in paths(n):
        h = p = a = 0
        for i,s in enumerate(w):
            if s == "U":
                a += h
                if w[i+1:i+2] == "D":
                    p += h
                h += 1
            else:
                h -= 1
        peaks[p] += 1
        areas[a] += 1
    return peaks,areas


def shift(p,j):
    return Counter({d+j:b for d,b in p.items()})


def update(m,r):
    v = [Counter({0:1}) for _ in range(m)]
    t = [v[0]]
    for i in range(m-1):
        for j in range(i+1,m):
            v[i],v[j] = v[i]+shift(v[j],r*(j-i)),shift(v[i],1)+v[j]
        t.append(v[i+1])
    return t


N = 11
direct = [rows(n) for n in range(N+1)]
assert update(N,1) == [a for a,_ in direct[1:]]
assert update(N,2) == [b for _,b in direct[1:]]
f = [1]+[0]*N
for d in reversed(range(N+1)):
    s = 1+(d+1)//2
    out = [1]+[0]*N
    for j in range(s,N+1):
        out[j] = sum(f[k]*out[j-s-k] for k in range(j-s+1))
    f = out
assert f == [sum(direct[n][0][j-n] for n in range(j+1)) for j in range(N+1)]
print("Both triangular weights and the continued fraction agree through degree 11.")
