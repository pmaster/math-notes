"""Rigorous real-ball certificates, using python-flint 0.8.0 or later."""
from flint import arb, ctx


ctx.prec = 180
pi = arb.pi()
target = (7 - arb(5).sqrt()) / 2


def enclosed(lo, hi):
    return arb(str(lo)).union(arb(str(hi)))


def parameters(d):
    x = d / 2
    alpha = 2 * (1 / (2 * x.cosh())).asin()
    r = x.tanh()
    return alpha, pi - 3 * alpha, r, 2 * r.asin()


def iso_bound(d):
    _, area, _, length = parameters(d)
    return arb(8) / 3 - 4 * area / (3 * (length + area))


def square_equation(d):
    x = d / 2
    alpha, _, _, _ = parameters(d)
    beta = 2 * (1 / (arb(2).sqrt() * x.cosh())).asin()
    return 5 * alpha + beta - 2 * pi


def boundary_penalty(alpha, r, length):
    """Each candidate angle is m*alpha. Test all possible nearest 2*pi multiples."""
    assert 6 * alpha < 2 * pi < 7 * alpha
    ideal_angle = pi - length
    assert 0 < ideal_angle < pi
    gap = min((m * alpha - ideal_angle - 2 * k * pi).abs_lower()
              for m in range(1, 7) for k in (-1, 0, 1))
    assert 0 < gap < pi
    return 2 * r * (1 - (gap / 2).cos())


def exceptional_certificate():
    lo, hi = '0.76217325482093', '0.76217325482094'
    assert square_equation(arb(lo)) > 0 > square_equation(arb(hi))
    alpha, area, r, length = parameters(enclosed(lo, hi))
    beta = 2 * pi - 5 * alpha
    surplus = 6 * alpha - 4 * beta
    penalty = boundary_penalty(alpha, r, length)
    u = area + length + surplus
    v = 4 * penalty + 3 * surplus
    assert u > v > 0
    assert area > 0 and surplus > 0
    boundary_fraction = (2 * area + surplus / 4) / (area + length - penalty + surplus / 4)
    bound = (11 - 3 * boundary_fraction) / 4
    assert bound < arb('2.377384') < target
    print('exceptional c upper bound:', bound.str(13))
    print('exceptional boundary penalty:', penalty.str(13))
    print('exceptional square surplus:', surplus.str(13))


def rational_constants():
    d = enclosed('0.76217', '0.76218')
    alpha, area, r, length = parameters(d)
    beta = 2 * (1 / (arb(2).sqrt() * (d / 2).cosh())).asin()
    surplus = 6 * alpha - 4 * beta
    penalty = boundary_penalty(alpha, r, length)
    assert area > arb('0.2345')
    assert length < arb('0.7445')
    assert surplus > arb('0.0612')
    assert penalty > arb('0.0138')
    _, area, _, length = parameters(arb('0.65'))
    assert area / length > arb(34) / 125
    print('verified the rational semiregular-band constants and A/L > 34/125 at 13/20')


def generic_cell(lo, hi, scale):
    d = enclosed(f'{lo}/{scale}', f'{hi}/{scale}')
    alpha, area, r, length = parameters(d)
    gamma = 2 * pi - 5 * alpha
    delta = 2 * (1 / (d.cosh() * (gamma / 2).tan())).atan()
    surplus = 2 * pi - 2 * gamma - 2 * delta - 2 * area
    penalty = boundary_penalty(alpha, r, length)
    denominator = area + length - penalty + surplus / 3
    if not (surplus > penalty and area + length - penalty > 3 * surplus and denominator > 0):
        return False
    boundary_fraction = (2 * area + surplus / 3) / denominator
    u = area + length - penalty + 2 * surplus
    v = 5 * surplus
    finite_correction = 4 * area / (3 * u - v)
    return (finite_correction < 3
            and arb(8) / 3 - 2 * boundary_fraction / 3 < arb('2.38196599'))


def second_charge_cell(lo, hi, scale):
    d = enclosed(f'{lo}/{scale}', f'{hi}/{scale}')
    alpha, area, r, length = parameters(d)
    gamma = 2 * pi - 5 * alpha
    delta = 2 * (1 / (d.cosh() * (gamma / 2).tan())).atan()
    surplus = 2 * pi - 2 * gamma - 2 * delta - 2 * area
    penalty = boundary_penalty(alpha, r, length)
    pair_index = (2 * pi - 2 * delta) / alpha
    u = area + length - penalty + 4 * surplus
    v = 10 * surplus
    if not (2 < pair_index < 3 and 4 * surplus / 3 > penalty and u > v > 0):
        return False
    boundary_fraction = (2 * area + surplus / 4) / (area + length - penalty + surplus / 4)
    finite_correction = 10 * area / (8 * u - 3 * v)
    return (finite_correction < 3
            and (arb(21) - 5 * boundary_fraction) / 8 < arb('2.38196599'))


def verify_generic_interval(lo, hi, scale, check=generic_cell):
    pending = [(lo, hi)]
    count = 0
    while pending:
        left, right = pending.pop()
        if check(left, right, scale):
            count += 1
            continue
        middle = (left + right) // 2
        assert left < middle < right, (left, right, scale)
        pending.extend([(left, middle), (middle, right)])
    print(f'generic c < 2.38196599 and finite correction < 3 throughout '
          f'[{lo}/{scale}, {hi}/{scale}] in {count} closed cells')


def main():
    lo, hi = '0.64858722576850', '0.64858722576852'
    assert iso_bound(arb(lo)) > target > iso_bound(arb(hi))
    assert iso_bound(arb('0.65')) < arb('2.381511') < target
    assert arb('2.38196599') < arb('2.381966') < target
    print(f'ordinary polygon threshold lies in [{lo}, {hi}]')
    exceptional_certificate()
    rational_constants()
    verify_generic_interval(61248210000, 65000000000, 100000000000)
    verify_generic_interval(54785800000, 61248210000, 100000000000, second_charge_cell)


if __name__ == '__main__':
    main()
