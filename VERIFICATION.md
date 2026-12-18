# Verification for version 1.0

The proofs are in [the paper](paper.pdf). The [test script](verify.py) uses exact integer and rational arithmetic for selected finite instances. Run **python verify.py** with Python 3.10 or later and assertions enabled. The standard library suffices. Two runs with Python 3.12.14 gave the same [recorded output](verification.txt).

## What the checks exercise

- The finite affine actions have cyclic witnesses to freeness and satisfy the permutation and translation identities on the sampled groups.
- Dyadic rounding is consistent on the tested levels. The label checks also compare pushforwards on adjacent blocks.
- Exact rational samples in dimensions through three test the inverse of the cylinder map, the bottom and side constraints and the fixed top face. Further checks cover the orientation correction and the scalar polygon with its collapsed interval.
- The final test compares signed powers and visit indices on a finite sequence of return times. The unrestricted asymptotic argument appears in the proof.

The tests do not establish continuity, convergence of the inverse limits, ergodicity, the Borel selection or the classification theorem. There is no Lean formalization in this version.

## Typesetting

Compile [paper.tex](paper.tex) twice with XeLaTeX, Times New Roman and TeX Gyre Termes Math. The current PDF has 24 A4 pages.

### [Original build](https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus/tree/ccb72c5db71a66bf932019de8402a7684149a8dd)

A second build from the source in a separate directory produced the same 24-page PDF and the same extracted text. Both builds used SOURCE_DATE_EPOCH=1797351391 and FORCE_SOURCE_DATE=1. Other font and TeX installations can change the PDF bytes. The embedded fonts, 12-point body type, 19-point baseline spacing, 6-point paragraph spacing and order of the end sections were checked against the PDF.
