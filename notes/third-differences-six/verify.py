"""Build both graded counting problems from the original cells and differences."""
from itertools import product
from pathlib import Path
from subprocess import run
from math import comb
import re
import sys


def matrix(label,rows):
    return label+" "+str(len(rows))+"\n"+"\n".join(" ".join(map(str,r)) for r in rows)+"\n"


def third():
    generators = set()
    for w in product(range(2), repeat=6):
        d = tuple(w[i+3]-3*w[i+2]+3*w[i+1]-w[i] for i in range(3))
        generators.add((1,)+d)
    return "amb_space 4\n"+matrix("monoid",sorted(generators))+"grading\n1 0 0 0\nHilbertSeries\n"


def rational(out):
    n = re.search(r'Hilbert series:\s*\n([\d\- ]+)\s*\ndenominator with \d+ factors:\s*\n([\d: ]+)',out)
    assert n
    num = list(map(int,n.group(1).split()))
    den = [1]
    for group in n.group(2).split():
        degree,power = map(int,group.split(':'))
        for _ in range(power):
            new = den+[0]*degree
            for i,x in enumerate(den):
                new[i+degree] -= x
            den = new
    return num,den


def verify(exe):
    from tempfile import TemporaryDirectory
    with TemporaryDirectory() as directory:
        path=Path(directory)/"third"
        path.with_suffix(".in").write_text(third(),encoding="ascii")
        run([str(exe),"-x=2",str(path)],check=True)
        num,den=rational(path.with_suffix(".out").read_text())
        assert den==[1,-4,6,-4,1]
        assert num==[1,59,375,401,-150,-84,30,80,-40]
        for n in range(5,9):
            actual=sum(c*comb(n-j+3,3) for j,c in enumerate(num) if n>=j)
            assert actual==112*n**3-34*n**2-38*n-13
        print("The numerator, denominator and cubic agree.")
        for n in range(1,5):
            observed={tuple(w[i+3]-3*w[i+2]+3*w[i+1]-w[i] for i in range(3))
                      for w in product(range(n+1),repeat=6)}
            assert len(observed)==sum(c*comb(n-j+3,3) for j,c in enumerate(num) if n>=j)

if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Usage: python verify.py path/to/normaliz")
    verify(Path(sys.argv[1]).resolve())
