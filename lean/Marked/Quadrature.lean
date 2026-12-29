import Marked.Samples

open Set Filter Topology MeasureTheory

namespace Marked

variable {Q W : Type*} [MeasurableSpace Q] {base : Measure Q} [Fintype W]

theorem union_cells (P : Cells base W) : (⋃ i ∈ Finset.univ, P.part i) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i,hi⟩ := P.cover x
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi⟩

/-- Use the masses of the cells for the input probability, which can be singular. -/
noncomputable def cellWeights (P : Cells base W) (μ : ProbabilityMeasure Q) : Weights W where
  w i := (μ : Measure Q).real (P.part i)
  nonneg _ := measureReal_nonneg
  total := by
    rw [← measureReal_biUnion_finset (P.disjoint.subset (subset_univ _))
      (fun i _ => P.measurable i), union_cells, measureReal_def, measure_univ, ENNReal.toReal_one]

theorem cell_uniform [Nonempty W] {μ : ProbabilityMeasure Q} (P : Cells (μ : Measure Q) W) :
    cellWeights P μ = uniformWeights W := by
  have e := (cellWeights P μ).total
  simp only [cellWeights,measureReal_def,P.mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  have w : (cellWeights P μ).w = (uniformWeights W).w := by
    funext i
    simp only [cellWeights,uniformWeights,measureReal_def,P.mass]
    exact eq_inv_of_mul_eq_one_right e
  have ext : ∀ a b : Weights W, a.w = b.w → a = b := by
    rintro ⟨a,_,_⟩ ⟨b,_,_⟩ e
    exact Weights.mk.injEq _ _ _ _ _ _ |>.mpr e
  exact ext _ _ w

variable [MetricSpace Q] [BorelSpace Q]

theorem cell_estimate (P : Cells base W) (μ : ProbabilityMeasure Q)
    (g : W → Q) (f : BoundedContinuousFunction Q ℝ) {ε : ℝ}
    (osc : ∀ i, ∀ x ∈ P.part i, dist (f (g i)) (f x) < ε) :
    dist (∑ i, (cellWeights P μ).w i * f (g i)) (∫ x, f x ∂(μ : Measure Q)) ≤ ε := by
  let h := fun i => (P.part i).indicator (fun _ => f (g i))
  have hi : ∀ i ∈ Finset.univ, Integrable (h i) (μ : Measure Q) :=
    fun i _ => (integrable_const _).indicator (P.measurable i)
  have e : (∑ i, (cellWeights P μ).w i * f (g i)) =
      ∫ x, ∑ i, h i x ∂(μ : Measure Q) := by
    rw [integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold h
    rw [integral_indicator (P.measurable i),setIntegral_const]
    rfl
  rw [e,dist_eq_norm,← integral_sub (integrable_finsetSum _ hi) (f.integrable _)]
  have bound : ∀ x, ‖(∑ i, h i x) - f x‖ ≤ ε := by
    intro x
    obtain ⟨i,xi⟩ := P.cover x
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · unfold h
      rw [Set.indicator_of_mem xi,← dist_eq_norm]
      exact (osc _ _ xi).le
    · intro j _ ji
      unfold h
      apply Set.indicator_of_notMem
      exact fun xj => ji (P.disjoint.elim (mem_univ _) (mem_univ _)
        (not_disjoint_iff.mpr ⟨x,xj,xi⟩))
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ := (μ : Measure Q))
      (f := fun x => (∑ i, h i x) - f x) (Eventually.of_forall bound)

variable {A : ℕ → Type*} [∀ j, Fintype (A j)] [CompactSpace Q]

def SmallCells (P : ∀ j, Cells base (A j)) (g : ∀ j, A j → Q) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ i, ∀ x ∈ (P j).part i, dist (g j i) x < ε

omit [BorelSpace Q] [CompactSpace Q] [∀ j, Fintype (A j)] in
theorem cells_dense {P : ∀ j, Cells base (A j)} {g : ∀ j, A j → Q}
    (h : SmallCells P g) : DenseGrids g := by
  intro x
  choose i hi using fun j => (P j).cover x
  refine ⟨i,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [h ε he] with j hj
  exact hj _ _ (hi j)

theorem cell_samples {P : ∀ j, Cells base (A j)} {g : ∀ j, A j → Q}
    (h : SmallCells P g) (μ : ProbabilityMeasure Q) :
    Samples g (fun j => cellWeights (P j) μ) μ := by
  intro f
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (half_pos he)
  filter_upwards [h δ hd] with j hj
  exact (cell_estimate (P j) μ (g j) f (fun i x hx => hu (hj i x hx))).trans_lt
    (half_lt_self he)

theorem permutation_iff [∀ j, Nonempty (A j)] {μ : ProbabilityMeasure Q}
    {P : ∀ j, Cells (μ : Measure Q) (A j)} {g : ∀ j, A j → Q}
    (h : SmallCells P g) {r : Q → Q} (hr : Continuous r) :
    (∃ σ, Approximates g σ r) ↔ MeasurePreserving r (μ : Measure Q) (μ : Measure Q) := by
  constructor
  · rintro ⟨σ,hσ⟩
    apply grid_preserves hσ hr
    have hd := cell_samples h μ
    simp_rw [cell_uniform] at hd
    exact hd
  · exact fun k => realize_permutations P g h k hr

end Marked
