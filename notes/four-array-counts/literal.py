"""Check all four problems by direct enumeration on small instances."""
from itertools import product


def windows(n):
    return sum(all(sum(w[j:j+6])<=3*n for j in range(3))
               for w in product(range(n+1),repeat=8))


def median(n):
    return len({tuple(sorted(w[j:j+3])[1] for j in range(7))
                for w in product(range(n+1),repeat=9)
                if all(a!=b for a,b in zip(w,w[1:]))})


def edges(n,distance):
    return [[j for j in range(3*n)
             if abs(i//3-j//3)+abs(i%3-j%3)==distance] for i in range(3*n)]


def colors(n):
    adj = edges(n,2)
    def extend(word,k):
        if len(word)==3*n:
            return 1
        i = len(word)
        return sum(extend(word+(v,),max(k,v+1)) for v in range(min(8,k+1))
                   if all(word[j]!=v for j in adj[i] if j<i))
    return extend((),0)


def corners(n):
    adj = edges(n,1)
    fixed = {0:0,2:1,3*n-3:2,3*n-1:3}
    free = [i for i in range(3*n) if i not in fixed]
    total = 0
    for values in product(range(4),repeat=len(free)):
        w = dict(fixed)
        w.update(zip(free,values))
        if any(sum(w[j]==w[i] for j in adj[i])>3 for i in w):
            continue
        for k in range(4):
            todo = [next(i for i in w if w[i]==k)]
            seen = set(todo)
            while todo:
                for j in adj[todo.pop()]:
                    if w[j]==k and j not in seen:
                        seen.add(j)
                        todo.append(j)
            if len(seen)!=sum(x==k for x in w.values()):
                break
        else:
            total += 1
    return total


if __name__ == "__main__":
    assert [windows(n) for n in range(4)] == [1,132,2902,27024]
    assert [median(n) for n in range(4)] == [0,2,193,2054]
    assert [colors(n) for n in range(1,5)] == [3,34,991,84521]
    assert [corners(n) for n in range(2,5)] == [8,104,670]
    print("Direct enumeration passed for all four counts.")
