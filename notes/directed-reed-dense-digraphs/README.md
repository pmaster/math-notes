# Two cases of the directed Reed conjecture

The conjecture bounds the number of colours needed to break every monochromatic directed cycle. The bound holds for every tournament, for orientations with a 3-degenerate complement, and for semicomplete digraphs whose two-way edges form a bipartite graph. [Proof and references](proof.md)

The Lean 4.33.1 file proves the critical-core and degree lemmas, and combines two extremal colouring estimates with the remaining case of the conjecture. The written proof establishes those two estimates using published tournament classifications. [Lean file](DirectedReed.lean)

Run `python verify_bounds.py` to reproduce the order and degree tables and check the finite cases. The proof gives algebraic inductions for all larger orders.
