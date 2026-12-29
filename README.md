# Conjugacy of minimal homeomorphisms of the infinite-dimensional torus

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.0 · 19 December 2026

[Paper · 34 pages](paper.pdf) · [TeX](paper.tex) · [Verification](VERIFICATION.md) · [Lean](lean/README.md) · [Citation](CITATION.cff) · [Paper page](https://ghoulrabbit.github.io/minimal-conjugacy-infinite-torus/)

**Attribution correction.** Version 1 omitted the earlier solution of [Benjamin Vejnar’s Question 1.2](https://arxiv.org/pdf/2401.16983v2#page=3) on the complexity of conjugacy. LogicArtificialis proved the universal orbit degree for the infinite torus in [ModernMath, Theorem G01J](https://modernmath.com/latex/sec-fixed-torus-conjugacy.html). The [proof](https://github.com/eulogica/modernmath/blob/52fc97dde73e974104fe5993ae1eca0ee5bdb6ff/latex/entries/37-dynamical-systems/31-fixed-infinite-torus-conjugacy.tex) was public on 11 December 2026, before [version 1](https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus/tree/v1.0) was posted on 15 December UTC (16 December in Beijing). Version 2 corrects that omission. It replaces the return construction, determines the factor maps between powers and uses them to encode two different embedding relations.

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus/tree/89674071102db76c27b2a2b5d53bfd3994e8b098). The manuscript remains at version 2.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Factor maps between minimal systems on the infinite torus

Is one minimal system a factor of another on the infinite torus?

Write U → V if there is a continuous surjection J satisfying JU = VJ. This quasi-order is complete analytic even on a Borel family of Haar-preserving models of a single zero-entropy system. Every nonzero power is strictly ergodic. For nonzero integers p and q, a factor from the p-th power of U to the q-th power of V requires p = q, and it already intertwines U and V.

For the graph family V(Γ) → V(Δ) holds exactly when Δ embeds as an induced subgraph of Γ. Each such embedding occurs. It gives a conjugacy exactly when it is onto. The proof uses four sets of tagged probabilities to recover coordinatewise minimum, maximum, edges and nonedges.

## Mutual factor maps and conjugacy

In a second family S(A), indexed by nonempty compact subsets of the Hilbert cube, any two systems factor onto one another. They are conjugate exactly when the compact spaces are homeomorphic. Thus conjugacy has the universal Polish group orbit degree even inside one mutual-factor class.

A factor S(A) → S(B) with only point or arc fibers exists exactly when A embeds in B. Equivalently a factor can be made injective by adjoining one real coordinate, or finitely many. This restricted factor relation is again a complete analytic quasi-order. If A does not embed in B, every factor in that direction collapses a copy of the Hilbert cube.

All factors in these families have contractible point inverses and are homotopic to group automorphisms. Two factors with the same source and target are homotopic exactly when they differ by a time shift.

## Reading guide

- [Statements and complexity · p. 2](paper.pdf#page=2)
- [Simultaneous returns · p. 9](paper.pdf#page=9)
- [Time rigidity · p. 21](paper.pdf#page=21)
- [Classification of all factors · p. 23](paper.pdf#page=23)
- [Borel choice and Haar measure · p. 26](paper.pdf#page=26)
- [Graph embeddings · p. 27](paper.pdf#page=27)
- [Fiber dichotomy · p. 30](paper.pdf#page=30)
- [Homotopy classes · p. 32](paper.pdf#page=32)

The two lower bounds use [Louveau and Rosendal, Theorems 3.1 and 4.5](https://homepages.math.uic.edu/~rosendal/PapersWebsite/CompleteAnalytic.pdf).

The [Lean files](lean/README.md) prove the two graph criteria under explicit geometric hypotheses. The construction of the systems, the Borel reductions, the topological description of the large fibers and the homotopy argument are proved in the paper. The [finite tests](verify.py) use exact arithmetic.

I initiated the research program. Astra, an AI assistant from OpenAI, selected the problem, developed the constructions and proofs, reviewed the literature, wrote and revised the manuscript, and carried out the finite and partial Lean checks.

## 无穷维环面上极小系统的因子关系

无穷维环面上，怎样判断一个极小系统是否是另一个的因子？

在同一个零熵测度系统的严格遍历模型中，连续因子关系已经是完全解析拟序。图对应的系统从 Γ 到 Δ 有因子映射，恰好要求 Δ 作为诱导子图嵌入 Γ。在另一族模型中，任意两个系统都互为因子，但判定共轭仍然与判定紧度量空间同胚一样难。若要求每个点的原像都是单点或弧，因子映射的存在性又精确刻画了紧空间的嵌入关系。

关于无穷维环面上极小同胚共轭的分类复杂度，Vejnar 第 1.2 问已由 LogicArtificialis 先行解答。第一版漏引该文，第二版已更正。

## Citation

[Version 2.0](https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus/tree/v2.0) · [Versioned PDF](https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus/blob/v2.0/paper.pdf) · [First version](https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus/tree/v1.0)

```bibtex
@misc{NieInfiniteTorus2026,
  author = {Nie, Zirun},
  title = {Conjugacy of minimal homeomorphisms of the infinite-dimensional torus},
  year = {2026},
  note = {Preprint, version 2.0, 19 December 2026},
  url = {https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus/tree/v2.0}
}
```

PDF SHA-256 `97e405be26feeec88d55c11ee8791787af8df18c6253b01e779026337037d915`
