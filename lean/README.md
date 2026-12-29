# A factor criterion from geometric data

The two main Lean statements are [`Marked.Cube.graph_factor_iff` and `Marked.Cube.graph_conjugacy_iff`](Marked/GraphFactors.lean). Fix two systems attached to graphs Γ and Δ, and nonzero integer powers p and q. Given the data below, a factor between the powers exists exactly when p = q and Δ embeds as an induced subgraph of Γ. For conjugacy the embedding must also be onto. The direction of the graph embedding is reversed.

The statements are conditional. They do not assert the existence of the torus models. In particular the Borel reductions and their completeness are results of the [paper](../paper.pdf), not theorems of this library.

## Lean 4.37.1

34 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

All 186 axiom sets agree with the Lean 4.19.0 record.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus/tree/89674071102db76c27b2a2b5d53bfd3994e8b098).

## Hypotheses of the factor criterion

[Models.lean](Marked/Models.lean) defines `Model`. In the notation of the paper, use the spaces Y_K and Y_L before transporting them to the torus. Take Ω to be the regular set X₀ in the common base. The labels are indexed by integers.

* [Recording.lean](Marked/Recording.lean) requires continuous observations separating points over a common base, equivariance of the index shift, finitely many differences inside a fiber, and return sequences for the base. The paper has at most one differing label. [Section.lean](Marked/Section.lean) requires simultaneous returns on the section, commuting symmetries and a visit to the section for every nonsingleton fiber.
* The two extensions are totally minimal. The target has both a singleton fiber and a nonsingleton fiber. The symmetry actions are injective and their time translates are distinguished on the base. Every sequence of finite permutations is available.
* [Labels.lean](Marked/Labels.lean) specifies a quotient chart on probability labels. Its last parameter is in [0,1] and maps to the parameter v = 2t − 1 of the paper. The chart construction and equality rule are proved there. [Quadrature.lean](Marked/Quadrature.lean) requires equal-mass cells of vanishing mesh with representative points. The concrete partitions are given in Theorem 9.1.
* [Lift.lean](Marked/Lift.lean) describes paired dense regular graphs. At an exceptional visit the shell indices tend to infinity, and the two adjacent grids use the same weights up to the two permutations. [Radius.lean](Marked/Radius.lean) specifies charts on the exceptional fibers and the exact-radius sequences approaching a prescribed source label. It derives the label tests for a proposed lift from those regular observations. No factor is part of the `Model` data.
* The ambient spaces satisfy the compactness, separation and countability hypotheses displayed in the files. Compactness and first countability of the weak probability space are used as hypotheses. [Lebesgue.lean](Marked/Lebesgue.lean) constructs the actual countable product probability of the unit intervals. The cube uses a compatible metric and indices starting at zero.

## Proof routes

1. [Partition](Marked/Partition.lean) and [Orbits](Marked/Orbits.lean) prove the closed partition and constant exponent arguments. [Factors](Marked/Factors.lean), [Section](Marked/Section.lean) and [OrbitRigidity](Marked/OrbitRigidity.lean) prove survival of a singular pair, equality of speeds and the divisibility test.
2. [Matching](Marked/Matching.lean) through [Readings](Marked/Readings.lean) connect Hall matching, weak limits and a continuous action on the cube. [Contraction](Marked/Contraction.lean), [Patches](Marked/Patches.lean) and [Structure](Marked/Structure.lean) prove contractibility of point inverses, the injectivity criterion and collapse of an arc in the noninjective case.
3. [Shells](Marked/Shells.lean), [Closure](Marked/Closure.lean) and [Lift](Marked/Lift.lean) prove existence of a continuous surjection from the paired observations. [Models](Marked/Models.lean) puts the two directions together for arbitrary marks.
4. [Lattice](Marked/Lattice.lean) and [Coordinates](Marked/Coordinates.lean) force a coordinate pullback. [Tags](Marked/Tags.lean) recovers ordered triples even with coinciding atoms. [Clique](Marked/Clique.lean), [GraphMarks](Marked/GraphMarks.lean) and [Embedding](Marked/Embedding.lean) establish the induced embedding criterion for the marked cube. [GraphFactors](Marked/GraphFactors.lean) supplies necessity, realization, and both equivalences for the systems.

The geometric construction in Sections 2–7, its instantiation of these data, the Borel and entropy arguments, the compactum extension and Hilbert cube dichotomy, and the homotopy calculation remain in the written proof.
