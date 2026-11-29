"""Check the three rational identities by exact polynomial cross-multiplication."""
from fractions import Fraction as F
from verify import BASES, CASES


def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]


def mul(*args):
    result=[1]
    for a in args:
        c=[0]*(len(result)+len(a)-1)
        for i,x in enumerate(result):
            for j,y in enumerate(a):
                c[i+j]+=x*y
        result=c
    return result


def fraction_of_form(even,odd):
    numerator,denominator=[0],[1]
    for r,u,v in zip(BASES,even,odd):
        bot=[1,0,-r]
        top=[0,0,r*u,r*v]
        numerator=add(mul(numerator,bot),mul(top,denominator))
        denominator=mul(denominator,bot)
    return numerator,denominator


def source(target):
    if target in (26,29):
        bot=mul([-1,1],[-1,2],[1,2],[-1,0,2],[-1,0,8])
        if target==26:
            return add(mul([12,-2],bot),mul([2],[-6,7,104,-40,-482,-32,512])),bot
        return add(bot,[-1,1,17,-5,-77,-8,80]),bot
    bot=mul([4],[-1,1],[-1,2],[-1,0,8])
    return add(mul([F(7,4),F(1,4)],bot),[7,-20,-57,154]),bot


def check():
    for target,(_,even,odd) in CASES.items():
        num,den=fraction_of_form(even,odd)
        top,bot=source(target)
        assert all(x==0 for x in add(mul(num,bot),mul([-1],top,den)))
        print(target,'rational identity verified')


if __name__=='__main__':
    check()
