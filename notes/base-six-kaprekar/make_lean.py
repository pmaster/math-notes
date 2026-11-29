"""Emit an independent exact arithmetic proof of all the possible base-six shapes."""
from itertools import combinations
from pathlib import Path

def literal(x):
    return "(" + " + ".join(x or ["(0 : ℤ)"]) + ")"

def claim(chain, center, serial):
    # Build the raw subtract-with-borrow digits algebraically for each occupied gap.
    # Work with integer expressions so a correction at a boundary needs no truncation.
    variables = ["m"+str(i) for i in range(len(chain))]
    h=[[] for _ in range(6)]
    r=[[] for _ in range(6)]
    for j,((lo,hi),m) in enumerate(zip(chain,variables)):
        h[lo].append(m)
        h[hi].append(m)
        gap=hi-lo
        if j==0:
            r[6-gap].append("1")
            r[5-gap].append("("+m+" - 1)")
        else:
            r[5-gap].append(m)
        if j+1==len(chain):
            r[gap-1].append("1")
            r[gap].append("("+m+" - 1)")
        else:
            r[gap].append(m)
    h[center].append("z");r[5].append("z")
    a,b,c,d,e,f=map(literal,h)
    raw=[literal(h[i])+" = "+literal(r[i]) for i in range(6)]
    if chain[0][1]-chain[0][0]==1:
        raw.append("1 < "+literal(variables))
    known=[f"(1 ≤ {a} ∧ 1 ≤ {b} ∧ {b} = {c} ∧ {c} = {d} ∧ {d} = {e} ∧ {a} ≤ {f} ∧ {f} < {a} + {b})",
           f"({a} = 0 ∧ {b} = {e} ∧ {c} = {d} ∧ {d} = {f} ∧ 1 ≤ {c} ∧ {b} ≤ {c})",
           f"({a} = 1 ∧ {b} = {d} - 1 ∧ {c} = {d} + 1 ∧ {e} = {d} + 1 ∧ {f} = 0 ∧ 1 ≤ {d})"]
    prefix=f"-- Sorted outer-to-inner digit pairs {chain}, center {center}.\n"
    prefix+=f"theorem case{serial:03d} ({' '.join(variables)} z : ℤ) "
    prefix+=" ".join(f"(_h{i} : 1 ≤ {m})" for i,m in enumerate(variables))
    return prefix+" (_hz : 0 ≤ z) :\n    ("+" ∧ ".join(raw)+") ↔\n    "+" ∨\n    ".join(known)+" := by omega\n"

def main():
    alphabet=list(combinations(range(6),2))
    cases=[]
    for count in range(1,6):
        for unordered in combinations(alphabet,count):
            chain=sorted(unordered,key=lambda p:p[0]-p[1])
            if any(not(a<=c and d<=b) for (a,b),(c,d) in zip(chain,chain[1:])):
                continue
            lo,hi=chain[-1]
            for center in range(lo,hi+1):
                cases.append(claim(chain,center,len(cases)))
    assert len(cases)==554
    out=Path(__file__).resolve().parent / "Certificate.lean"
    header="import Mathlib.Tactic\n\nnamespace BaseSixKaprekar\n\n"
    algebra = """
-- Clearing denominators in the sum over the three parametrized families.
theorem generating_function_identity {R : Type*} [CommRing R] (x : R) :
    ((x-1)*(1-x^2)*(1-x^3)*(1-x^4)*(1-x^5) + x^6*(1-x^3) +
      (1-x^2)*(1-x^4) + x^6*(1-x^2)*(1-x^3)*(1-x^5)) *
      ((x-1)^3*(x+1)^2*(x^2+1)*(x^2+x+1)*(x^4+x^3+x^2+x+1)) =
      x*(-x^14+x^8-x^5+x^4-x^2-x-1)*(1-x^2)*(1-x^3)*(1-x^4)*(1-x^5) := by ring

theorem recurrence_denominator {R : Type*} [CommRing R] (x : R) :
    (x-1)^3*(x+1)^2*(x^2+1)*(x^2+x+1)*(x^4+x^3+x^2+x+1) =
      -1-x+x^3+2*x^4+2*x^5+x^6-x^7-2*x^8-2*x^9-x^10+x^12+x^13 := by ring
"""
    out.write_text(header+"\n".join(cases)+algebra+"\nend BaseSixKaprekar\n",encoding="utf-8",newline="\n")

if __name__=="__main__":
    main()
