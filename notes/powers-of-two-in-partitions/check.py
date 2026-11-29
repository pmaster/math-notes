"""Compare literal multiplicities, the convolution and its finite error bound."""
from collections import Counter


def partitions(n, largest):
    if n == 0:
        yield ()
        return
    for part in range(1, min(n, largest) + 1):
        for tail in partitions(n - part, part):
            yield (part,) + tail


if __name__ == "__main__":
    p = []
    for n in range(41):
        words = list(partitions(n, n))
        p.append(len(words))
        frequency = Counter(part for word in words for part in word)
        total = sum(count for part, count in frequency.items()
                    if part >= 2 and part.bit_count() == 1)
        convolution = sum(((r & -r).bit_length() - 1)*p[n-r] for r in range(1,n+1))
        assert total == convolution
        if n:
            error = sum(p[:n]) - total
            digit_sum = n.bit_count() + sum(r.bit_count()*(p[n-r]-p[n-r-1])
                                            for r in range(1,n))
            assert error == digit_sum and 0 <= error <= n.bit_length()*p[n-1]
    print("Literal enumeration, convolution, digit-sum identity and bound agree through 40.")
