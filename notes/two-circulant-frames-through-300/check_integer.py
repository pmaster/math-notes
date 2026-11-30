"""Independent standard-library check of Colbrook-format contraction certificates.

Uses rounded Gaussian integers for correlations and exact packed-row integer
products for the inverse defect. See PROOF.md for error bounds.
"""
import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path


def nearest(n, d):
    return (2*n + d) // (2*d)


def product(z, w):
    """Integer real/imaginary components of z times conjugate(w)."""
    x, y = z
    u, v = w
    return x*u + y*v, y*u - x*v


def defect_numerator(weights, coarse, target):
    """Maximum absolute row sum of target*I - weights*coarse, over integers."""
    n = len(weights)
    cmax = max(abs(v) for row in coarse for v in row)
    product_bound = cmax * max(sum(map(abs, row)) for row in weights)
    width = max(1, ((2*max(product_bound, cmax)).bit_length()+7)//8)
    base = 1 << (8*width)
    assert base > 2*product_bound and base > 2*cmax
    unit = (base**n - 1) // (base-1)
    packed = [int.from_bytes(b''.join((v+cmax).to_bytes(width, 'little')
                                     for v in row), 'little') for row in coarse]
    worst = 0
    for i, row in enumerate(weights):
        value = sum(w*b for w, b in zip(row, packed))
        value += (product_bound - cmax*sum(row))*unit
        digits = value.to_bytes(n*width, 'little')
        errors = 0
        for j in range(n):
            entry = int.from_bytes(digits[j*width:(j+1)*width], 'little')-product_bound
            errors += abs(entry - (target if i == j else 0))
        worst = max(worst, errors)
    return worst


def check(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    assert data['format'] == 'hermitian-conference-cayley-contraction-v1'
    d = data['dimension']
    assert type(d) is int and d >= 3
    h, n = (d-1)//2, d-1
    p, D = data['anchor_half_angle_numerators'], data['anchor_half_angle_denominator']
    selected = data['selected_variables']
    weights, MD = data['inverse_numerators'], data['inverse_denominator']
    assert len(p) == h+n and all(type(v) is int for v in p)
    assert len(selected) == len(set(selected)) == n
    assert all(type(j) is int and 0 <= j < len(p) for j in selected)
    assert len(weights) == n and all(len(row) == n for row in weights)
    assert all(type(v) is int for row in weights for v in row)
    assert all(type(v) is int and v > 0 for v in (D, MD, data['radius_numerator'], data['radius_denominator']))
    Q, S = 1 << 64, 1 << 20
    anchors = [(nearest(Q*(D*D-v*v), D*D+v*v), nearest(Q*2*D*v, D*D+v*v)) for v in p]
    a = [(0, 0)] + anchors[:h] + ([(Q, 0)] if d % 2 == 0 else [])
    a += [(x, -y) for x, y in reversed(anchors[:h])]
    b = [(Q, 0)] + anchors[h:]
    assert len(a) == len(b) == d
    phases = [[(a, j, 1), (a, d-j, -1)] for j in range(1, h+1)]
    phases += [[(b, j, 1)] for j in range(1, d)]
    residual, coarse = [], []
    for s in range(1, d//2+1):
        components = [0] if 2*s == d else [0, 1]
        r, i = 0, 0
        for seq in (a, b):
            for j, z in enumerate(seq):
                u, v = product(z, seq[(j+s) % d])
                r += u
                i += v
        residual.extend((r, i)[k] for k in components)
        derivatives = []
        for idx in selected:
            dr, di = 0, 0
            for seq, j, sign in phases[idx]:
                u, v = product(seq[j], seq[(j+s) % d])
                x, y = product(seq[(j-s) % d], seq[j])
                dr -= 2*sign*(v-y)
                di += 2*sign*(u-x)
            derivatives.append((dr, di))
        for k in components:
            coarse.append([nearest(S*value[k], Q*Q) for value in derivatives])
    K = Fraction(max(sum(map(abs, row)) for row in weights), MD)
    a_bound = Fraction(max(abs(sum(w*f for w, f in zip(row, residual))) for row in weights), MD*Q*Q)
    a_bound += K * Fraction(6*d, Q)
    b_bound = Fraction(defect_numerator(weights, coarse, MD*S), MD*S)
    b_bound += K*n*(Fraction(1, 2*S) + Fraction(24, Q))
    radius = Fraction(data['radius_numerator'], data['radius_denominator'])
    self_map = a_bound + b_bound*radius + 16*d*K*radius**2
    contraction = b_bound + 32*d*K*radius
    if not (b_bound < 1 and self_map < radius and contraction < 1):
        raise ValueError(f'd={d} fails the exact contraction inequalities')
    return {'dimension':d, 'certificate_sha256':hashlib.sha256(raw).hexdigest(),
            'a':str(a_bound), 'b':str(b_bound), 'K':str(K), 'r':str(radius),
            'self_map':str(self_map), 'contraction':str(contraction), 'passed':True}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('start', type=int)
    parser.add_argument('stop', type=int)
    parser.add_argument('--certificates', type=Path, default=Path('cases'))
    parser.add_argument('--out', type=Path, default=Path('independent_checks.jsonl'))
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Run Python without -O to retain certificate format checks.')
    with args.out.open('w', encoding='utf-8') as handle:
        for d in range(args.start, args.stop+1):
            result = check(args.certificates/f'conference_certificate_d{d}.json')
            if result['dimension'] != d:
                raise ValueError('Dimension disagrees with file name')
            handle.write(json.dumps(result)+'\n')
            handle.flush()
            print(f'd={d} PASS', flush=True)
