import Marked.Matching

open Set Filter Topology MeasureTheory

namespace Marked

variable {Q : Type*} [MetricSpace Q] {A : ℕ → Type*} {g : ∀ j, A j → Q}
    {σ τ : ∀ j, Equiv.Perm (A j)} {r s : Q → Q}

/-- Sequential test at every marked point of the limiting cube. -/
def DenseGrids (g : ∀ j, A j → Q) : Prop :=
  ∀ x : Q, ∃ i : ∀ j, A j, Tendsto (fun j => g j (i j)) atTop (𝓝 x)

theorem follows_grid (h : Approximates g σ r) (hr : Continuous r) {x : Q}
    {i : ∀ j, A j} (hi : Tendsto (fun j => g j (i j)) atTop (𝓝 x)) :
    Tendsto (fun j => g j (σ j (i j))) atTop (𝓝 (r x)) := by
  refine ((hr.tendsto x).comp hi).congr_dist ?_
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h ε he] with j hj
  simp only [Function.comp_apply,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  rw [dist_comm]
  exact hj _

theorem grid_unique (dense : DenseGrids g) (h : Approximates g σ r)
    (k : Approximates g σ s) (hr : Continuous r) (hs : Continuous s) : r = s := by
  funext x
  obtain ⟨i,hi⟩ := dense x
  exact tendsto_nhds_unique (follows_grid h hr hi) (follows_grid k hs hi)

theorem grid_id (g : ∀ j, A j → Q) : Approximates g (fun _ => 1) id := by
  intro ε he
  exact Eventually.of_forall fun _ _ => by simpa using he

theorem grid_comp [CompactSpace Q] (h : Approximates g σ r) (k : Approximates g τ s)
    (hs : Continuous s) : Approximates g (fun j => τ j * σ j) (s ∘ r) := by
  intro ε he
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hs) (ε/2) (half_pos he)
  filter_upwards [h δ hd,k _ (half_pos he)] with j hj kj
  intro i
  refine (dist_triangle _ (s (g j (σ j i))) _).trans_lt ?_
  exact (add_lt_add (kj _) (hu (hj i))).trans_eq (add_halves ε)

theorem grid_inverse [CompactSpace Q] (h : Approximates g σ r) (hs : Continuous s)
    (inv : Function.LeftInverse s r) : Approximates g (fun j => (σ j)⁻¹) s := by
  intro ε he
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hs) ε he
  filter_upwards [h δ hd] with j hj
  intro i
  have ht := hu (hj ((σ j).symm i))
  rw [Equiv.apply_symm_apply,inv _,dist_comm] at ht
  exact ht

/-- Surjectivity follows by taking inverse images along the finite permutations. -/
theorem grid_onto [CompactSpace Q] (dense : DenseGrids g) (h : Approximates g σ r)
    (hr : Continuous r) : Function.Surjective r := by
  intro y
  obtain ⟨i,hi⟩ := dense y
  let a := fun j => g j ((σ j).symm (i j))
  have hc := (isCompact_range hr).isClosed
  have ha : Tendsto (fun j => r (a j)) atTop (𝓝 y) := by
    refine hi.congr_dist (Metric.tendsto_nhds.mpr ?_)
    intro ε he
    filter_upwards [h ε he] with j hj
    have hb := hj ((σ j).symm (i j))
    rw [Equiv.apply_symm_apply] at hb
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] using hb
  exact hc.mem_of_tendsto ha (Eventually.of_forall fun j => mem_range_self (a j))

end Marked
