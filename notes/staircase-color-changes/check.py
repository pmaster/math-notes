from itertools import product


def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c


def plus(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]


def direct(m):
    cells=[(i,j) for i in range(m) for j in range(i+1)]
    neighbors=[[j for j,(a,b) in enumerate(cells) if abs(r-a)+abs(c-b)==1] for r,c in cells]
    def scan(w,limit):
        if len(w)==len(cells): return 1
        total=0
        for value in range(min(3,limit+1)):
            z=w+(value,)
            if all(sum(z[i]!=z[j] for j in neighbors[i] if j<len(z))<=1 for i in range(len(z))):
                total+=scan(z,max(limit,value+1))
        return total
    return scan((),0)


def main():
    d=[1,-1,-2]
    numerator=plus(mul(d,d),mul(plus(d,[0,2]),plus(d,[0,2])))
    den=mul(mul(d,d),[1,-1])
    target=[0,7,-4,-17,4,12]
    # W = 1 + 3x + x*F, where F has numerator target and denominator den.
    assert numerator+[0,0] == [2*x for x in plus(mul([1,3],den),[0]+target)]
    assert den==[1,-3,-1,7,0,-4]
    for n in range(1,7):
        L=n+1
        count=0
        for word in product(range(3),repeat=L):
            marks=[v for v in word if v]
            if marks==sorted(marks) and not any(a==b and a for a,b in zip(word,word[1:])):
                count+=2**max(0,len(marks)-1)
        assert 54*count==2**(n+4)*(3*n+8)+27+(7-6*n)*(-1)**n
        if n<=3: assert direct(n+2)==count
    print("Rational identity, parity formulas and direct small triangles agree.")


if __name__=="__main__":
    main()
