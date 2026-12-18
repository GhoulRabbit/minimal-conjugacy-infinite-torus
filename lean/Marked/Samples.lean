import Marked.Grid
import Marked.Mixtures

open Set Filter Topology MeasureTheory

namespace Marked

/-- Nonnegative weights on a finite grid. -/
structure Weights (W : Type*) [Fintype W] where
  w : W → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

variable {W : Type*} [Fintype W]

noncomputable def uniformWeights (W : Type*) [Fintype W] [Nonempty W] : Weights W where
  w _ := (Fintype.card W : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have h : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ h]

theorem estimate (a : Weights W) {f g : W → ℝ} {ε : ℝ}
    (e : ∀ i, dist (f i) (g i) < ε) :
    dist (∑ i, a.w i * f i) (∑ i, a.w i * g i) ≤ ε := by
  rw [Real.dist_eq,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, a.w i * ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (a.nonneg i)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (e i).le) (a.nonneg i)
    _ = ε := by rw [← Finset.sum_mul,a.total,one_mul]

variable {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q] {A : ℕ → Type*}
    [∀ j, Fintype (A j)] {g : ∀ j, A j → Q} {σ : ∀ j, Equiv.Perm (A j)} {r : Q → Q}

/-- Weak convergence expressed directly by sums, including boundary atoms. -/
def Samples (g : ∀ j, A j → Q) (a : ∀ j, Weights (A j)) (μ : ProbabilityMeasure Q) : Prop :=
  ∀ f : BoundedContinuousFunction Q ℝ,
    Tendsto (fun j => ∑ i, (a j).w i * f (g j i)) atTop (𝓝 (∫ x, f x ∂(μ : Measure Q)))

variable [CompactSpace Q] {a : ∀ j, Weights (A j)} {μ : ProbabilityMeasure Q}

theorem grid_transport (h : Approximates g σ r) (hc : Continuous r) (d : Samples g a μ) :
    Samples (fun j i => g j (σ j i)) a (push hc.measurable μ) := by
  intro f
  change Tendsto _ _ (𝓝 (∫ x, f x ∂Measure.map r (μ : Measure Q)))
  rw [integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  refine (d (f.compContinuous ⟨r,hc⟩)).congr_dist ?_
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (half_pos he)
  filter_upwards [h δ hd] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm]
  refine lt_of_le_of_lt (estimate _ ?_) (half_lt_self he)
  exact fun i => hu (hj i)

theorem uniform_reindex [Nonempty W] (s : Equiv.Perm W) (f : W → ℝ) :
    (∑ i, (uniformWeights W).w i * f (s i)) = ∑ i, (uniformWeights W).w i * f i :=
  Equiv.sum_comp s (fun i => (Fintype.card W : ℝ)⁻¹ * f i)

/-- Permutation limits preserve the common weak limit of uniform counting measures. -/
theorem grid_preserves [∀ j, Nonempty (A j)] (h : Approximates g σ r)
    (hc : Continuous r) (d : Samples g (fun j => uniformWeights (A j)) μ) :
    MeasurePreserving r (μ : Measure Q) (μ : Measure Q) := by
  refine ⟨hc.measurable,ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro f
  have hd := grid_transport h hc d f
  have he : (fun j => ∑ i, (uniformWeights (A j)).w i * f (g j (σ j i))) =
      (fun j => ∑ i, (uniformWeights (A j)).w i * f (g j i)) :=
    funext fun j => uniform_reindex (σ j) (fun i => f (g j i))
  rw [he] at hd
  exact tendsto_nhds_unique hd (d f)

end Marked
