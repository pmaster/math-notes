"""Enumerate Hardin's words without assuming the union bound."""
from itertools import product
from math import comb


def good(word):
    repeated = [u for u,v in zip(word,word[1:]) if u==v]
    return all(abs(u-v)!=1 for u,v in zip(repeated,repeated[1:]))


if __name__ == "__main__":
    for n,expected in enumerate([2,9,64,617,7616,114695],start=1):
        q=n+1
        count=sum(map(good,product(range(q),repeat=n)))
        assert count==expected
        assert (q**n-count)*q**4 <= q**n*comb(n-1,2)*2*(q-1)
    print("All six literal counts and bounds agree.")
