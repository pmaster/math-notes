"""Check a 75-vertex spine with subdivided pair-cover chords."""
from itertools import accumulate

SIZES = (0, 13, 5, 8, 7, 11, 4, 11, 0)
LINKS = ((0, 5), (2, 6), (3, 8), (1, 4), (1, 7))

def pair_cover():
    lengths = [1 if k == 0 else k + 2 for k in SIZES]
    starts = list(accumulate(lengths, initial=0))
    anchors = [a + k for a, k in zip(starts, SIZES)]
    pairs = [(a + i, a + k + 1) for a, k in zip(starts, SIZES) for i in range(k)]
    pairs += [(anchors[i], anchors[j]) for i, j in LINKS]
    return starts[-1], sorted(tuple(sorted(pair)) for pair in pairs)
def longest(n, pairs):
    assert n >= 2 and all(0 <= a < b < n for a, b in pairs)
    assert len(set(pairs)) == len(pairs)
    assert {v for ab in pairs for v in ab} == set(range(n))
    moves = [[] for _ in range(n)]
    for a in range(n-1):
        moves[a].append((a+1,1))
    for a,b in pairs:
        moves[a].append((b,2))

    def encode(d):
        minima = {}
        for v,(deg,c) in sorted(d.items()):
            minima.setdefault(c,v)
        return tuple((v,deg,minima[c]) for v,(deg,c) in sorted(d.items()))

    def save(store,key,value):
        if value > store.get(key,-1):
            store[key] = value

    states = {():0}
    peak = 1
    for a,edges in enumerate(moves):
        for b,w in edges:
            new = dict(states)
            for key,score in states.items():
                d = {u:(deg,c) for u,deg,c in key}
                da,ca = d.get(a,(0,a))
                db,cb = d.get(b,(0,b))
                if ca==cb or da >= (1 if a==0 else 2) or db >= (1 if b==n-1 else 2):
                    continue
                d[a] = da+1,ca
                d[b] = db+1,ca
                for u,(deg,c) in list(d.items()):
                    if c==cb:
                        d[u] = deg,ca
                save(new,encode(d),score+w)
            states = new
            peak = max(peak,len(states))
        new = {}
        for key,score in states.items():
            d = {u:(deg,c) for u,deg,c in key}
            deg,c = d.pop(a,(0,a))
            if deg not in ((1,) if a in (0,n-1) else (0,2)):
                continue
            if deg and all(k!=c for _,k in d.values()) and a!=n-1:
                continue
            save(new,encode(d),score)
        states = new
    assert states.keys()=={()}
    return states[()],peak


if __name__ == "__main__":
    n, pairs = pair_cover()
    score, peak = longest(n, pairs)
    print(f"{n} original vertices, {len(pairs)} pairs, maximum length {score}, peak {peak} states")
    assert n == 75 and score == n - 1
