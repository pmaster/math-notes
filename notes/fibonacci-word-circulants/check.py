"""Compute the literal determinants by fraction-free integer elimination."""
def determinant(rows):
    if not rows:
        return 1
    n = len(rows)
    sign = denominator = 1
    for k in range(n-1):
        pivot = next((i for i in range(k, n) if rows[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            rows[pivot], rows[k] = rows[k], rows[pivot]
            sign *= -1
        p = rows[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                num = p*rows[i][j] - rows[i][k]*rows[k][j]
                assert num % denominator == 0
                rows[i][j] = num // denominator
        denominator = p
    return sign * rows[-1][-1]


def check():
    word = "0"
    while len(word) < 100:
        word = "".join("01" if x == "0" else "0" for x in word)
    fib, luc = [0, 1], [2, 1]
    for i in range(2, 12):
        fib.append(fib[-1] + fib[-2])
        luc.append(luc[-1] + luc[-2])
    for seq, start in ((fib, 2), (luc, 3)):
        for i in range(start, len(seq)):
            n = seq[i]
            if n > 100:
                break
            rows = [[int(word[(a+b) % n]) for b in range(n)] for a in range(n)]
            assert abs(determinant(rows)) == seq[i-2]
    assert abs(determinant([[0,1,0], [1,0,0], [0,0,1]])) == 1
    print("Verified Fibonacci lengths through 89 and Lucas lengths through 76.")


if __name__ == "__main__":
    check()
