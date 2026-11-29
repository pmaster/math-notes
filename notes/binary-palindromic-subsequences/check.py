"""Independent exhaustive subsequence sets, outer-letter counts, and extremizing words."""
from functools import cache
from itertools import product


@cache
def outer(word):
    answer = 1
    for letter in set(word):
        answer += 1
        left, right = word.index(letter),word.rindex(letter)
        if left < right:
            answer += outer(word[left+1:right])
    return answer


def literal(word):
    strings = {""}
    for c in word:
        strings |= {u+c for u in strings}
    return sum(u==u[::-1] for u in strings)


bound = [1,2,3,5]
for n in range(4,81):
    bound.append(3+bound[n-2]+bound[n-4])
for n in range(16):
    best = 0
    for letters in product("01",repeat=n):
        w = "".join(letters)
        p = outer(w)
        if n<=10:
            assert p==literal(w)
        best = max(best,p)
    assert best==bound[n]
examples = ["","0","11","010","0110"]
for n in range(5,81):
    w = examples[n-2]
    c = "1" if w[0]=="0" else "0"
    examples.append(c+w+c)
assert all(outer(w)==bound[n] for n,w in enumerate(examples))
print("Literal sets through 10, every binary word through 15, extremizers through 80.")
