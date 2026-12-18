import Marked.Mixtures

open Set Filter Topology MeasureTheory
open scoped unitInterval ENNReal

namespace Marked

variable {Q : Type*} [MeasurableSpace Q]

noncomputable def mix (μ ν : ProbabilityMeasure Q) (t : I) : ProbabilityMeasure Q :=
  ⟨ENNReal.ofReal t • (ν : Measure Q) + ENNReal.ofReal (1 - (t : ℝ)) • (μ : Measure Q), by
    constructor
    simp [Measure.add_apply,Measure.smul_apply,total_weights]⟩

theorem mix_zero (μ ν : ProbabilityMeasure Q) : mix μ ν 0 = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [mix]

theorem mix_one (μ ν : ProbabilityMeasure Q) : mix μ ν 1 = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [mix]

theorem mix_self (μ : ProbabilityMeasure Q) (t : I) : mix μ μ t = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  change ENNReal.ofReal t • (μ : Measure Q) +
    ENNReal.ofReal (1 - (t : ℝ)) • (μ : Measure Q) = (μ : Measure Q)
  rw [← add_smul,total_weights,one_smul]

theorem push_mix {r : Q → Q} (hr : Measurable r) (μ ν : ProbabilityMeasure Q) (t : I) :
    push hr (mix μ ν t) = mix (push hr μ) (push hr ν) t := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map r (ENNReal.ofReal t • (ν : Measure Q) +
    ENNReal.ofReal (1 - (t : ℝ)) • (μ : Measure Q)) = _
  rw [Measure.map_add _ _ hr,Measure.map_smul,Measure.map_smul]
  rfl

variable [TopologicalSpace Q] [OpensMeasurableSpace Q]

theorem mix_test (μ ν : ProbabilityMeasure Q) (t : I) (f : BoundedContinuousFunction Q ℝ) :
    (∫ x, f x ∂(mix μ ν t : Measure Q)) =
      (t : ℝ) * (∫ x, f x ∂(ν : Measure Q)) +
      (1 - (t : ℝ)) * (∫ x, f x ∂(μ : Measure Q)) := by
  let a := ENNReal.ofReal t
  let b := ENNReal.ofReal (1 - (t : ℝ))
  have h₁ : Integrable f (a • (ν : Measure Q)) :=
    (f.integrable _).smul_measure ENNReal.ofReal_ne_top
  have h₂ : Integrable f (b • (μ : Measure Q)) :=
    (f.integrable _).smul_measure ENNReal.ofReal_ne_top
  change (∫ x, f x ∂(a • (ν : Measure Q) + b • (μ : Measure Q))) = _
  rw [integral_add_measure h₁ h₂,integral_smul_measure,integral_smul_measure]
  simp only [a,b,smul_eq_mul,ENNReal.toReal_ofReal t.property.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2)]

theorem mix_cont (ν : ProbabilityMeasure Q) :
    Continuous (fun w : I × ProbabilityMeasure Q => mix w.2 ν w.1) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [mix_test]
  have h : Continuous (fun t : I × ProbabilityMeasure Q => (t.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact ((h.mul continuous_const).add ((continuous_const.sub h).mul
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
      continuous_snd))).tendsto w

noncomputable def slide (v w t : I) : I :=
  ⟨(1 - (t : ℝ)) * (v : ℝ) + (t : ℝ) * (w : ℝ), by
    have h := sub_nonneg.mpr t.property.2
    exact ⟨add_nonneg (mul_nonneg h v.property.1) (mul_nonneg t.property.1 w.property.1),
      (add_le_add (mul_le_of_le_one_right h v.property.2)
        (mul_le_of_le_one_right t.property.1 w.property.2)).trans_eq (sub_add_cancel _ _)⟩⟩

theorem slide_zero (v w : I) : slide v w 0 = v := by
  apply Subtype.ext
  simp [slide]

theorem slide_one (v w : I) : slide v w 1 = w := by
  apply Subtype.ext
  simp [slide]

theorem slide_self (v t : I) : slide v v t = v := by
  apply Subtype.ext
  simp only [slide,← add_mul,sub_add_cancel,one_mul]

theorem slide_cont (w : I) : Continuous (fun t : I × I => slide t.2 w t.1) := by
  unfold slide
  fun_prop

/-- Move the scalar first and move the probability only after the scalar is fixed.
This order makes the homotopy well defined at collapsed intervals. -/
noncomputable def early (t : I) : I :=
  ⟨min (2 * (t : ℝ)) 1, le_min (mul_nonneg (by norm_num) t.property.1) zero_le_one,
    min_le_right _ _⟩

noncomputable def late (t : I) : I :=
  ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.property.2]) zero_le_one⟩

theorem early_cont : Continuous early := by unfold early; fun_prop
theorem late_cont : Continuous late := by unfold late; fun_prop

theorem stages (t : I) : late t = 0 ∨ early t = 1 := by
  rcases le_total (2 * (t : ℝ)) 1 with h | h
  · exact Or.inl (Subtype.ext (max_eq_right (sub_nonpos.mpr h)))
  · exact Or.inr (Subtype.ext (min_eq_right h))

theorem stages_zero : early 0 = 0 ∧ late 0 = 0 := by
  constructor <;> apply Subtype.ext <;> norm_num [early,late]

theorem stages_one : early 1 = 1 ∧ late 1 = 1 := by
  constructor <;> apply Subtype.ext <;> norm_num [early,late]

end Marked
