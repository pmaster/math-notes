"""Build the project, check theorem types and axioms, and replay the auxiliary Lean files."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
PROOFS = {
    "BlaschkeBoundary": ("S_mo_490333", "disproof"),
    "GreedyCoprime": ("S_oeis_a400792", "solution"),
    "DivisorSums": ("S_oeis_a387724", "solution"),
    "DecimalRemainders": ("S_oeis_a284814", "solution"),
    "SquareCutGrowth": ("S_oeis_a400685", "solution"),
    "HighlyComposite": ("S_arxiv_2608_17045", "disproof"),
    "ReloidCompletions": ("S_opg_decomposition_of_completions_of_reloids", "disproof"),
    "OrbitalPolynomials": ("S_arxiv_2609_01866", "disproof"),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUXILIARY = [
    "notes/brownian-frontier-intersections/CutAtTwoVisits.lean",
    "notes/synchronous-reflection-exterior-disc/Nonconvergence.lean",
    "notes/synchronous-reflection-exterior-disc/ExteriorCore.lean",
    "notes/synchronous-reflection-exterior-disc/AnnularSeparation.lean",
    "notes/synchronous-reflection-exterior-disc/BrownianExcursions.lean",
    "notes/online-permutation-embedding/BellmanDrop.lean",
    "notes/random-permutation-universality/ShiftPacking.lean",
    "notes/rigid-shy-couplings/Intertwining.lean",
    "notes/rigid-shy-couplings/CheckedSteps.lean",
]


def check_output(output):
    for names in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output):
        unexpected = {name.strip() for name in names.split(",")} - ALLOWED
        if unexpected:
            raise ValueError(f"Unexpected axioms: {unexpected}")


def main():
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    for module, (statement, theorem) in PROOFS.items():
        target = f"type_of% @_root_.OMA.{statement}.main"
        if theorem == "disproof":
            target = f"¬ ({target})"
        source = (f"import MathNotes.{module}\nexample : {target} := _root_.OMA.{theorem}\n"
                  f"#print axioms OMA.{theorem}\n")
        if module == "ReloidCompletions":
            for name in ["first_and_third_fail", "second_fails", "clause_four", "clause_five"]:
                source += f"#print axioms ReLoidProof.{name}\n"
        if module == "HighlyComposite":
            source += "#print axioms HCN.refutes_both\n"
        p = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, cwd=ROOT,
                           encoding="utf-8", stdout=subprocess.PIPE, check=True)
        if f"'OMA.{theorem}' depends on axioms:" not in p.stdout and "does not depend on any axioms" not in p.stdout:
            raise ValueError(f"No axiom report for {module}")
        check_output(p.stdout)
        print(module, p.stdout.strip(), flush=True)
    for file in AUXILIARY:
        p = subprocess.run(["lake", "env", "lean", file], cwd=ROOT, check=True,
                           encoding="utf-8", stdout=subprocess.PIPE)
        check_output(p.stdout)
        print(file, "checked", flush=True)


if __name__ == "__main__":
    main()
