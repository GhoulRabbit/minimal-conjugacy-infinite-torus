import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Combinatorics.Hall.Finite

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Marked

/-- Finite cells of equal, positive, finite mass. No conditions are imposed on
the boundaries beyond measurability and an unambiguous assignment of points. -/
structure Cells {Q : Type*} [MeasurableSpace Q] (μ : Measure Q) (W : Type*) where
  part : W → Set Q
  measurable : ∀ i, MeasurableSet (part i)
  disjoint : univ.PairwiseDisjoint part
  cover : ∀ x, ∃ i, x ∈ part i
  c : ℝ≥0∞
  positive : c ≠ 0
  bounded : c ≠ ∞
  mass : ∀ i, μ (part i) = c

variable {Q W : Type*} [MeasurableSpace Q] {μ : Measure Q} {r : Q → Q}

theorem union_measure (P : Cells μ W) (s : Finset W) :
    μ (⋃ i ∈ s, P.part i) = (s.card : ℝ≥0∞) * P.c := by
  rw [measure_biUnion_finset (P.disjoint.subset (subset_univ _))
    (fun i _ => P.measurable i)]
  simp_rw [P.mass]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Hall's condition uses the measure of a preimage. The map r may be many-to-one. -/
theorem match_cells [Fintype W] (P : Cells μ W) (hr : MeasurePreserving r μ μ) :
    ∃ σ : Equiv.Perm W, ∀ i, ∃ x ∈ P.part i, r x ∈ P.part (σ i) := by
  classical
  let t := fun i => Finset.univ.filter fun j => ∃ x ∈ P.part i, r x ∈ P.part j
  have hall : ∀ s : Finset W, s.card ≤ (s.biUnion t).card := by
    intro s
    let u := s.biUnion t
    have hm : MeasurableSet (⋃ j ∈ u, P.part j) :=
      u.measurableSet_biUnion (fun j _ => P.measurable j)
    have hs : (⋃ i ∈ s, P.part i) ⊆ r ⁻¹' (⋃ j ∈ u, P.part j) := by
      intro x hx
      obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp hx
      obtain ⟨j,xj⟩ := P.cover (r x)
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_biUnion.mpr
        ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _, x,xi,xj⟩⟩,xj⟩
    have h := measure_mono (μ := μ) hs
    rw [hr.measure_preimage hm.nullMeasurableSet,union_measure,union_measure,
      ENNReal.mul_le_mul_iff_left P.positive P.bounded] at h
    exact Nat.cast_le.mp h
  obtain ⟨f,hf,ht⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,
    fun i => (Finset.mem_filter.mp (ht i)).2⟩

variable {A : ℕ → Type*} [MetricSpace Q]

/-- A varying family of finite permutations, tested at its marked grid points. -/
def Approximates (g : ∀ j, A j → Q) (σ : ∀ j, Equiv.Perm (A j)) (r : Q → Q) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ i, dist (g j (σ j i)) (r (g j i)) < ε

/-- Equal cells of vanishing radius realize any continuous measure-preserving map. -/
theorem realize_permutations [CompactSpace Q] [∀ j, Fintype (A j)]
    (P : ∀ j, Cells μ (A j)) (g : ∀ j, A j → Q)
    (mesh : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ i, ∀ x ∈ (P j).part i, dist (g j i) x < ε)
    (hr : MeasurePreserving r μ μ) (hc : Continuous r) :
    ∃ σ, Approximates g σ r := by
  choose σ hσ using fun j => match_cells (P j) hr
  refine ⟨σ,?_⟩
  intro ε he
  have half := half_pos he
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) (ε/2) half
  filter_upwards [mesh δ hd,mesh (ε/2) half] with j ha hb
  intro i
  obtain ⟨x,hx,hy⟩ := hσ j i
  refine (dist_triangle _ (r x) _).trans_lt ?_
  have k := hu (ha i x hx)
  rw [dist_comm] at k
  exact (add_lt_add (hb _ _ hy) k).trans_eq (add_halves ε)

end Marked
