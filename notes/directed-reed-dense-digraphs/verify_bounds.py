"""Check finite steps and sample the two symbolic inductions in PROOF.md."""


def degree_cap(k, biclique_number):
    p = k - 1
    q = 2 * k - 3 - biclique_number
    return p + q * q // p


def main():
    oriented_order = {4: 13, 5: 19, 6: 24}
    tournament_order = [0, 1, 3, 7, 11, 19, 24, 30, 36, 42]
    bipartite_order = {
        k: min(tournament_order[i] + tournament_order[k - i] for i in range(k + 1))
        for k in range(4, 10)
    }
    assert tuple(bipartite_order.values()) == (6, 10, 14, 18, 22, 30)
    assert [i for i in range(9) if tournament_order[i] + tournament_order[8 - i] <= 22] == [4]
    for k in range(6, 1001):
        if k >= 7:
            previous = oriented_order[k - 1]
            assert previous + 6 - 1 >= 28
            oriented_order[k] = previous + 6
        if k >= 10:
            previous = bipartite_order[k - 1]
            assert previous + 5 - 1 >= 27
            bipartite_order[k] = previous + 5

    for k, order in oriented_order.items():
        cap = degree_cap(k, 1)
        assert cap == 5 * k - 13 + 4 // (k - 1)
        assert order - 1 - cap >= k
        if k >= 6:
            assert order == 6 * k - 12

    assert degree_cap(4, 2) == 6
    for k, order in bipartite_order.items():
        cap = degree_cap(k, 2)
        assert cap == 5 * k - 17 + 9 // (k - 1)
        if k >= 9:
            assert order == 5 * k - 15
            assert order > cap

    exceptions = {
        k: [(n, degree_cap(k, 2) - n + 1) for n in range(bipartite_order[k], degree_cap(k, 2) + 1)]
        for k in range(4, 9)
    }
    assert exceptions == {
        4: [(6, 1)],
        5: [(10, 1)],
        6: [(14, 1)],
        7: [(18, 2), (19, 1)],
        8: [(22, 3), (23, 2), (24, 1)],
    }

    print('k  oriented_order  oriented_cap  missing  bipartite_order  bipartite_cap')
    for k in range(4, 13):
        order = oriented_order[k]
        cap = degree_cap(k, 1)
        print(k, order, cap, order - 1 - cap, bipartite_order[k], degree_cap(k, 2))
    print('Arithmetic checks passed through k=1000. Symbolic inductions are in PROOF.md.')


if __name__ == '__main__':
    main()
