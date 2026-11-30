"""Read McKay's nonisomorphic Hasse diagrams, select (3+1)-free orders and test every shape."""

import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import time

from search import compute, partitions


def eligible(lines):
    for line in lines:
        parts = line.split()
        n, edges = map(int, parts[:2])
        assert len(parts) == edges + 2
        up = [0] * n
        for p in parts[2:]:
            i, j = (v - 48 for v in p)
            assert 0 <= i < j < n
            up[i] |= 1 << j
        down = [0] * n
        for i in range(n - 1, -1, -1):
            cover = up[i]
            while cover:
                bit = cover & -cover
                cover ^= bit
                up[i] |= up[bit.bit_length() - 1]
        for i, row in enumerate(up):
            while row:
                bit = row & -row
                row ^= bit
                down[bit.bit_length() - 1] |= 1 << i
        incomparable = [((1 << n) - 1) ^ (row | down[i] | (1 << i)) for i, row in enumerate(up)]
        for inc in incomparable:
            # The incomparable set of the fourth point may not contain a 3-chain.
            if any(inc >> j & 1 and up[j] & inc and down[j] & inc for j in range(n)):
                break
        else:
            yield tuple(up)


def check_batch(batch):
    checked = strict = comparisons = 0
    for up in batch:
        counts = compute(up)
        for shape, (e, t) in counts.items():
            if e < t:
                raise ValueError(dict(relations=up, shape=shape, elementary=e, strong=t))
            strict += e > t
        # The elementary expansion of a poset of height h has at most h factors.
        # Larger shapes have zero tableaux and coefficient zero.
        comparisons += len(counts)
        checked += 1
    return checked, strict, comparisons


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('input', type=Path)
    ap.add_argument('--workers', type=int, default=2)
    args = ap.parse_args()
    compressed = args.input.suffix == '.gz'
    source = gzip.open if compressed else open
    n = int(''.join(filter(str.isdigit, args.input.name)))
    catalog = {1:(1,1),2:(2,2),3:(5,5),4:(16,15),5:(63,49),6:(318,173),7:(2045,639),8: (16999, 2469), 9: (183231, 9997), 10: (2567284, 43109)}
    started = time.monotonic()
    with source(args.input, 'rb') as f:
        orders = list(eligible(f))
    with source(args.input, 'rb') as f:
        input_count = sum(1 for _ in f)
    assert (input_count, len(orders)) == catalog[n], (input_count, len(orders))
    print('eligible', n, len(orders), flush=True)
    totals = [0, 0, 0]
    with ProcessPoolExecutor(args.workers) as pool:
        for result in pool.map(check_batch, itertools.batched(orders, 24)):
            totals = [x + y for x, y in zip(totals, result)]
            if totals[0] % 2400 == 0:
                print('checked', totals[0], flush=True)
    assert totals[0] == len(orders)
    report = dict(order=n, catalog_input_sha256=hashlib.sha256(args.input.read_bytes()).hexdigest(),
                  posets_read=input_count, eligible=totals[0], strict=totals[1],
                  tested_shapes=totals[2], all_shapes=len(orders)*len(partitions(n,n)),
                  wall_seconds=round(time.monotonic()-started, 2))
    args.input.with_name(f'census-{n}.json').write_text(json.dumps(report, indent=2))
    print(json.dumps(report), flush=True)
