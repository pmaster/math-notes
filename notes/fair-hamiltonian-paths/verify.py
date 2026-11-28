"""Build fair directed path families and check their arc counts directly."""
from collections import Counter
from itertools import combinations


def quaternion(a, b):
    # Code 4*s + 2*x + y represents (-1)^s i^x j^y in Q8.
    sa, ia, ja = a >> 2, (a >> 1) & 1, a & 1
    sb, ib, jb = b >> 2, (b >> 1) & 1, b & 1
    sign = sa ^ sb ^ (ia * ib) ^ (ja * jb) ^ (ja * ib)
    return (sign << 2) + ((ia ^ ib) << 1) + (ja ^ jb)


def path_for_order(order, mul):
    path = [0]
    for s in order:
        previous = path
        shift = mul[previous[-1]][s]
        path = list(previous)
        power = shift
        while power not in previous:
            path.extend(mul[power][p] for p in previous)
            power = mul[power][shift]
    return path


def verify(mul, S):
    n, d = len(mul), len(S)
    arcs = {(a,mul[a][s]):i for a in range(n) for i,s in enumerate(S)}
    subgroup = {0}
    todo = [0]
    while todo:
        u = todo.pop()
        for s in S:
            v = mul[u][s]
            if v not in subgroup:
                subgroup.add(v)
                todo.append(v)
    z = [0]*d
    seen = {}
    history = []
    while tuple(z) not in seen:
        seen[tuple(z)] = len(history)
        idx = sorted(range(d),key=lambda i:(z[i],i))
        path = path_for_order([S[i] for i in idx],mul)
        assert set(path)==subgroup and len(path)==len(subgroup)
        if len(subgroup)<n:
            return None
        assert sorted(path)==list(range(n))
        counts = Counter(arcs[a,b] for a,b in zip(path,path[1:]))
        update = [d*counts[i]-(n-1) for i in range(d)]
        assert sum(z[i]*update[i] for i in range(d)) <= min(z)-max(z)
        history.append(path)
        z = [x+y for x,y in zip(z,update)]
    start = seen[tuple(z)]
    paths = history[start:]
    used = Counter()
    for path in paths:
        for left in range(n):
            translated = [mul[left][p] for p in path]
            assert sorted(translated)==list(range(n))
            for edge in zip(translated, translated[1:]):
                assert edge in arcs
                used[edge] += 1
    assert set(used)==set(arcs) and len(set(used.values()))==1
    return len(paths),next(iter(used.values()))


def direct_product_table(a,b,mul_a,mul_b):
    return [[b*mul_a(i//b,j//b)+mul_b(i%b,j%b) for j in range(a*b)] for i in range(a*b)]


if __name__ == '__main__':
    C2C4=direct_product_table(2,4,lambda x,y:(x+y)%2,lambda x,y:(x+y)%4)
    Q8=[[quaternion(i,j) for j in range(8)] for i in range(8)]
    assert Q8[1][1]==Q8[2][2]==Q8[3][3]==4
    assert Q8[2][1]==3 and Q8[1][2]==7
    assert all(Q8[Q8[a][b]][c]==Q8[a][Q8[b][c]] for a in range(8) for b in range(8) for c in range(8))
    for name,table in [('C2xC4',C2C4),('Q8',Q8)]:
        count=0
        max_period=0
        for size in range(1,8):
            for S in combinations(range(1,8),size):
                witness = verify(table,S)
                if witness is not None:
                    count += 1
                    max_period=max(max_period,witness[0])
        assert count==108
        print(f'{name}: {count} generating subsets verified; largest period {max_period}.')
    Q8C3=direct_product_table(8,3,quaternion,lambda x,y:(x+y)%3)
    for S, expected in [((1,3,6),(60,460)),((1,2,3,4,6),(50,230)),((1,3,4,6,12,18),(72,276))]:
        witness=verify(Q8C3,S)
        assert witness==expected
        print('Q8xC3',S,witness)
