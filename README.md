# Conjugacy of minimal homeomorphisms of the infinite-dimensional torus

Zirun Nie · Qiuzhen College, Tsinghua University · 16 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Citation file](CITATION.cff) · [Paper page](https://ghoulrabbit.github.io/minimal-conjugacy-infinite-torus/)

## What is the classification complexity of minimal invertible systems on the infinite-dimensional torus up to topological conjugacy?

The relation is Borel bireducible with the universal orbit equivalence relation of Polish group actions. This answers Benjamin Vejnar’s Question 1.2. The same degree occurs for flip conjugacy and topological orbit equivalence. The result persists among Haar-preserving models of one zero-entropy probability system for which every nonzero power is strictly ergodic.

[Vejnar, Question 1.2, p. 3](https://arxiv.org/pdf/2401.16983v2#page=3) specifies the countable product of circles. [Peng, Theorem 1.3](https://arxiv.org/pdf/2512.24031v1#page=3) gives an anti-classification result on the two-dimensional torus. An [earlier fixed-space construction](https://github.com/GhoulRabbit/minimal-conjugacy-fixed-compactum/tree/v1.0) uses a disconnected space, where connected components distinguish the exceptional fibers. On the torus, the entire space is one component.

## How do powers change the classification?

Theorem 1.1 assigns a homeomorphism S(K) of the infinite-dimensional torus to each nonempty compact subset K of the Hilbert cube by a Borel map. Fix K and L and nonzero integers p and q. Compare the p-th power of S(K) with the q-th power of S(L). All three tests require that K and L be homeomorphic. Given that requirement, each row gives the exact additional condition.

| Test | Additional condition |
| --- | --- |
| A homeomorphism sends each orbit of the first system into an orbit of the second | q divides p |
| A homeomorphism sends each orbit onto an orbit | abs(p) = abs(q) |
| The two powers are topologically conjugate | p = q |

The tests give the same answers with Haar-preserving homeomorphisms. Every nonzero power has zero topological entropy. The original maps are mutually conjugate by measure-preserving homeomorphisms on invariant dense Gδ sets of full measure.

The construction reads probability vectors from progressively higher torus coordinates. A relative approximation by homeomorphisms keeps the resulting space homeomorphic to the torus. Asymptotic classes identify the fibers of the extension. The limiting motion between two visits to the exceptional set detects the homeomorphism type of K and the direction of time.

## 无限维环面上极小可逆动力系统的拓扑共轭具有怎样的分类复杂度？

Vejnar 第 1.2 问指定了圆周的可数直积。定理 1.1 和推论 1.2 给出的答案是，拓扑共轭、翻转共轭和拓扑轨道等价都与波兰群作用的通用轨道等价关系 Borel 双可约。即使要求保 Haar 测度、每个非零幂严格遍历，并且限定在同一个零熵概率系统的模型里，这个结论仍然成立。

构造把希尔伯特立方体的非空紧子集 K 以 Borel 可测的方式送到同胚 S(K)。设 p、q 为非零整数。S(K) 的 p 次幂与 S(L) 的 q 次幂拓扑共轭，当且仅当 K 与 L 同胚且 p = q。若只要求存在同胚将前者的每条轨道映入后者的一条轨道，指数条件变为 q 整除 p。若要求映满，指数条件变为绝对值相等。

## Verification and contributions

The 24-page paper contains the proofs. The finite tests include 120,280 affine identities, 3,000 compositions of dyadic projections, 16,800 cylinder and truncated-cone round trips, and 139,968 comparisons of powers and visit indices. These are exact checks of finite examples. No Lean formalization is claimed.

[Finite tests](verify.py) · [Recorded output](verification.txt) · [Scope and reproduction](VERIFICATION.md)

Run python verify.py with Python 3.10 or later, the standard library and assertions enabled. To typeset the paper, run XeLaTeX twice on paper.tex with Times New Roman and TeX Gyre Termes Math installed.

Zirun Nie initiated the research program on open problems in mathematical logic. Astra, an OpenAI Codex assistant, selected Vejnar’s question, developed the constructions and proofs, compared the argument with the source papers, carried out a second review of the geometric and dynamical steps, and wrote and revised the manuscript and the finite checks.

## Citation

[Version 1.0](https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus/tree/v1.0) · [Versioned PDF](https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus/blob/v1.0/paper.pdf) · [Source repository](https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus)

Zirun Nie. Conjugacy of minimal homeomorphisms of the infinite-dimensional torus. Preprint, version 1.0, 16 December 2026. https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus/tree/v1.0

```bibtex
@misc{NieInfiniteTorus2026,
  author = {Nie, Zirun},
  title = {Conjugacy of minimal homeomorphisms of the infinite-dimensional torus},
  year = {2026},
  note = {Preprint, version 1.0, 16 December 2026},
  url = {https://github.com/GhoulRabbit/minimal-conjugacy-infinite-torus/tree/v1.0}
}
```

PDF SHA-256 `755d578ac430a1681a48a2db0de1e7bfede091c007bc663e00ffa72b3a2c329e`
