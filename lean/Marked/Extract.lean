import Marked.Grid
import Marked.Labels

open Set Filter Topology MeasureTheory
open scoped unitInterval

namespace Marked

variable {Q : Type*} [MetricSpace Q] [CompactSpace Q]
    {A : ℕ → Type*} {g : ∀ j, A j → Q} {perm : ∀ j, Equiv.Perm (A j)}

/-- Pointwise convergence along *all* convergent selections of grid points,
on arbitrary subsequences of levels, forces uniform convergence on the grids. -/
theorem grid_uniform {r : Q → Q} (hr : Continuous r)
    (test : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ i : ∀ n, A (φ n), ∀ x,
      Tendsto (fun n => g (φ n) (i n)) atTop (𝓝 x) →
      Tendsto (fun n => g (φ n) (perm (φ n) (i n))) atTop (𝓝 (r x))) :
    Approximates g perm r := by
  classical
  intro ε he
  by_contra bad
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  push Not at h
  choose i hi using h
  obtain ⟨x,ψ,hψ,lim⟩ := CompactSpace.tendsto_subseq (fun n => g (φ n) (i n))
  have ht := test (φ ∘ ψ) (hφ.comp hψ) (fun n => i (ψ n)) x lim
  have hl := ht.dist ((hr.tendsto x).comp lim)
  rw [dist_self] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds he)).exists
  exact not_lt_of_ge (hi (ψ n)) hn

variable [MeasurableSpace Q] [BorelSpace Q] {D E : Type*}
    [TopologicalSpace D] [TopologicalSpace E] [T2Space E] {K L : Set (ProbabilityMeasure Q)}

omit [CompactSpace Q] in
theorem slice_cont (P : Chart K D) (u v : I) :
    Continuous (fun x => P.q (pointMass x) u v) :=
  P.cont.comp (point_cont.prodMk (continuous_const.prodMk continuous_const))

theorem slice_embedding (U : Chart L E) (u v : I) :
    IsClosedEmbedding (fun x => U.q (pointMass x) u v) :=
  (slice_cont U u v).isClosedEmbedding fun _ _ e => point_inj ((U.same ..).mp e).1

/-- The exact-radius test in the paper, restricted to point masses on a
single slice. The conclusion supplies a continuous map as well as its limit. -/
theorem read_points (P : Chart K D) (U : Chart L E) {J : D → E} (hJ : Continuous J)
    (dense : DenseGrids g) (u v : I)
    (test : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ i : ∀ n, A (φ n), ∀ x,
      Tendsto (fun n => g (φ n) (i n)) atTop (𝓝 x) →
      Tendsto (fun n => U.q (pointMass (g (φ n) (perm (φ n) (i n)))) u v)
        atTop (𝓝 (J (P.q (pointMass x) u v)))) :
    ∃ r : Q → Q, Continuous r ∧ Approximates g perm r ∧
      ∀ x, U.q (pointMass (r x)) u v = J (P.q (pointMass x) u v) := by
  have emb := slice_embedding U u v
  have mem : ∀ x, ∃ y, U.q (pointMass y) u v = J (P.q (pointMass x) u v) := by
    intro x
    obtain ⟨i,hi⟩ := dense x
    exact emb.isClosed_range.mem_of_tendsto (test id strictMono_id i x hi)
      (Eventually.of_forall fun n => mem_range_self (g n (perm n (i n))))
  choose r hr using mem
  have hc : Continuous r := by
    rw [emb.isInducing.continuous_iff]
    exact (show (fun x => U.q (pointMass x) u v) ∘ r =
      J ∘ fun x => P.q (pointMass x) u v from funext hr).symm ▸ (hJ.comp (slice_cont P u v))
  refine ⟨r,hc,grid_uniform hc ?_,hr⟩
  intro φ hφ i x hx
  rw [emb.isInducing.tendsto_nhds_iff]
  have k := test φ hφ i x hx
  rw [← hr x] at k
  exact k

end Marked
