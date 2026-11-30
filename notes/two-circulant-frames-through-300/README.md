# Two-circulant equiangular tight frames through dimension 300

For every dimension from 166 through 300, the certificates here prove that two vectors and their cyclic shifts generate a tight frame of twice as many equiangular lines as dimensions. They also prove the smooth-family statement of Iverson, Jasper and Mixon’s Conjecture 34 in these dimensions. Combined with their Theorem 35, the strong conjecture holds through dimension 300 with its stated exception at 4. Their existence conjecture includes dimension 4. [Mathematical proof](proof.md) · [Original conjectures and Theorem 35](https://arxiv.org/html/2410.17379v1)

Iverson, Jasper and Mixon supplied the numerical starting frames. Matthew J. Colbrook developed the rational contraction certificate and published certificates for dimensions 166, 209, 256 and 1505. His catalogue also reported calculations through 256. This note supplies all 135 certificates for the consecutive range 166–300, a second exact checker, and the smooth-family conclusion for that range. [Colbrook’s certificate archive](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/addad03d17dd3db10bec3c196ce2e4ebcade10f5/references/colbrook-frames-2026-09-11/conference-proof.md)

## Reproduce the calculation

Extract the two archives into separate directories. Each contains a Python checker, inputs and exact reports. With Python 3.10 or later, run the first command in the first directory and the second in the other directory.

    python -I check_integer.py 166 256
    python -I check_integer.py 257 300

The checker uses integer arithmetic and exact fractions. An independent interval verifier also passed every case. Each ZIP includes a guide for regenerating the rational witnesses. [Dimensions 166–256](two-circulant-etf-166-256.zip) · [Dimensions 257–300](two-circulant-etf-257-300.zip) · [Checksums](SHA256SUMS)

The Lean proof constructs the two generating vectors from normalized correlation identities via the finite Fourier transform. The mathematical note proves the certificate inequalities imply existence and smoothness. [Lean synthesis proof](Synthesis.lean) · [Standalone certificate checker](check_integer.py)
