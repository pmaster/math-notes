"""Verify R. J. Mathar's order-seven recurrence for OEIS A239230."""
import sympy as sp


def multipliers(n):
    return [
        24 * (365025561*n-1672569283) * (n-1) * (n-2) * (2*n-1),
        -4 * (n-2) * (27129169947*n**3-209577621466*n**2+463278020461*n-314084557758),
        2 * (-28823853823*n**4+487259692534*n**3-3105214937957*n**2+8814274338098*n-9143920331436),
        4 * (276083065830*n**4-4172118623320*n**3+24824880820695*n**2-69263721795041*n+75832154222148),
        -587491214125*n**4+9941738070620*n**3-75070680472775*n**2+281912285021344*n-413197788157152,
        2 * (-1186924847911*n**4+26108844767699*n**3-211936472383904*n**2+757584729548632*n-1009721693733312),
        4 * (2*n-11) * (328530544924*n**3-5280431217363*n**2+28334632524947*n-50473913356356),
        -72 * (4143100547*n-18456753180) * (n-6) * (2*n-11) * (2*n-13)
    ]


def verify():
    from sympy.polys.fields import field
    _, z = field("z", sp.QQ)
    T = sp.symbols("T")
    q = 1+z+z*z
    x = z*(1+z)/q**2
    v = (1+z*z)/q
    a = -x*v.diff(z)/(v*x.diff(z))
    theta = x/x.diff(z)
    derivatives = [a]
    for _ in range(4):
        derivatives.append(theta*derivatives[-1].diff(z))
    left = 0
    for j in range(8):
        p = sp.Poly(multipliers(T+j)[j], T)
        left += x**j * sum(int(p.nth(k))*derivatives[k] for k in range(5))
    initial = [0,1,1,4,9,36,112,428]
    remainder = [sum(multipliers(n)[j]*initial[n-j] for j in range(n+1)) for n in range(8)]
    assert remainder[-1] == 1138854670092
    assert left == sum(c*x**n for n,c in enumerate(remainder))
    print("Remainder coefficients:", remainder)


if __name__ == "__main__":
    verify()

