# Verification of version 2.0

[Paper](paper.pdf) · [Source](paper.tex) · [Lean scope and commands](lean/README.md) · [Finite checks](verify.py)

The proof is in the paper. Two independent checks address different parts of the argument.

## Formal statements

The [Lean development](lean/Marked.lean) checks the deduction from the geometric data to the factor and conjugacy criteria for graphs, including the converse direction. It also verifies a criterion for arbitrary marks, contraction of point inverses under the stated hypotheses and the orbit time obstruction. The final equivalences assume the two systems, the return property and the regular and singular observations described in [Models.lean](lean/Marked/Models.lean). The torus construction itself, descriptive complexity and homotopy statements are outside this formalization.

A clean build and axiom audit of 33 proof modules, one aggregate import and 186 named results are recorded in [lean/verification.txt](lean/verification.txt).

## Finite checks

Run `python verify.py` under Python 3.10 or later with assertions enabled. No third-party package is needed. Compare standard output with [verification.txt](verification.txt). Arithmetic uses integers and rational numbers.

| Argument | Check |
| --- | --- |
| Free affine actions and returns, §2 | For symmetric groups of degrees 2 through 4 check coset actions and witnesses for freeness. For ordered speed pairs check the prescribed phase identities, including opposite signs. |
| Simplex projections and changes of coordinates, §§2–6 | Test independent dyadic rounding, two-block interpolation, radial cylinder maps including degenerate faces, determinant corrections, polygon gauges and regularization. |
| Label maps and contraction, §9 | Enumerate Hall inequalities in small examples, match cells for a noninjective tent map, check independence of representatives and verify sampled contraction identities. |
| Graph coding, §11 | Decode the four tags after all maps from a four-element set to a three-element set. The diffuse background is recorded separately. Test graph pairs with injections for vertex counts (3,3), (4,2) and (4,3). Test all uniformly distributed functions from the square of a three-element chain to the chain for both lattice operations. |
| Large fibers, §12 | Recover inputs of finite cubes through dimension five from mixtures on disjoint pairs and check that each cube has constant image. |

The graph check finds 2,352 induced embeddings in 14,208 trials. Dropping the complement would accept 4,146 further cases. These counts describe these exact finite lists. They have no probabilistic interpretation.

## Rebuilding the PDF

Compile `paper.tex` with XeLaTeX twice. The text face is Times New Roman and the mathematics uses TeX Gyre Termes Math. The supplied PDF has 34 pages. Its SHA-256 digest is `5811aa270fdc994914a6f4d805543e7625f69c71c29235479f9ec853cc081c1a`. Font and TeX versions can change the bytes of a rebuild.
