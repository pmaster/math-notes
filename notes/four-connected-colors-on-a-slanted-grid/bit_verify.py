"""Independent Boolean-witness count using absolute grid positions."""

from functools import cache
from itertools import product


colors = range(4)
columns = list(product(colors, repeat=3))


@cache
def crossing(a, b):
    constraints = [(i,j) for i,x in enumerate(a) for j,y in enumerate(b)
                   if x == y and abs(i-j) + abs(i-j-1) == 1]
    return [sum(1 << z for z in range(8)
                if all(((m >> i) ^ (z >> j)) & 1 == 0 for i,j in constraints))
            for m in range(8)]


def update(a, old, b):
    links = crossing(a, b)
    image = links[0]
    for m in range(1,8):
        if (old >> m) & 1:
            if links[m] & 1:
                return None
            image |= links[m]
    return image


def system():
    states = [((0,x,2), 5) for x in colors]  # frontier can be 000 or 010.
    ix = {s:i for i,s in enumerate(states)}
    mat, stop = [], []
    for a, old in states:
        row, final = [], 0
        for b in columns:
            im = update(a, old, b)
            if im is None:
                continue
            t = b, im
            if t not in ix:
                ix[t] = len(states)
                states.append(t)
            row.append(ix[t])
            if b[0] == 1 and b[2] == 3 and im & 4 == 0:
                final += 1
        mat.append(row)
        stop.append(final)
    return mat, stop


def main():
    import verify
    matrix, v = system()
    w = [v]
    for _ in range(12):
        w.append([sum(w[-1][j] for j in row) for row in matrix])
    assert all(sum(c*w[12-i][j] for i,c in enumerate(verify.den)) == 0
               for j in range(len(v)))
    a = [0,0] + [sum(y[:4]) for y in w]
    assert all(sum(c*a[n-i] for i,c in enumerate(verify.den) if i<=n)
               == (verify.num[n] if n < len(verify.num) else 0)
               for n in range(len(a)))
    print(f"{len(v)} Boolean-witness states, {sum(map(len,matrix))} transitions.")


if __name__ == "__main__":
    main()
