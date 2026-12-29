import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.UnitInterval

open Set Filter Topology MeasureTheory
open scoped unitInterval ENNReal

namespace Marked

variable {Q : Type*} [MeasurableSpace Q]

noncomputable def pointMass (x : Q) : ProbabilityMeasure Q := ⟨Measure.dirac x, inferInstance⟩

noncomputable def push {r : Q → Q} (hr : Measurable r) (μ : ProbabilityMeasure Q) :
    ProbabilityMeasure Q := ⟨(μ : Measure Q).map r, by
      constructor
      rw [Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem push_point {r : Q → Q} (hr : Measurable r) (x : Q) :
    push hr (pointMass x) = pointMass (r x) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_dirac' hr x

theorem point_inj [MeasurableSingletonClass Q] :
    Function.Injective (pointMass (Q := Q)) := by
  intro x y he
  by_contra ne
  have h := congrArg (fun μ : ProbabilityMeasure Q => (μ : Measure Q) {x}) he
  change Measure.dirac x {x} = Measure.dirac y {x} at h
  simp [Measure.dirac_apply', Ne.symm ne] at h

theorem push_comp {r s : Q → Q} (hr : Measurable r) (hs : Measurable s)
    (μ : ProbabilityMeasure Q) : push hs (push hr μ) = push (hs.comp hr) μ := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map hs hr

theorem push_inj {r s : Q → Q} (hr : Measurable r) (hs : Measurable s)
    (left : Function.LeftInverse s r) : Function.Injective (push hr) := by
  have inv : Function.LeftInverse (push hs) (push hr) := by
    intro μ
    rw [push_comp]
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (s ∘ r) (μ : Measure Q) = (μ : Measure Q)
    rw [show s ∘ r = id from funext left,Measure.map_id]
  exact inv.injective

theorem total_weights (t : I) :
    ENNReal.ofReal t + ENNReal.ofReal (1 - (t : ℝ)) = 1 := by
  rw [← ENNReal.ofReal_add t.property.1 (sub_nonneg.mpr t.property.2),add_sub_cancel,
    ENNReal.ofReal_one]

noncomputable def blend (x y : Q) (t : I) : ProbabilityMeasure Q :=
  ⟨ENNReal.ofReal t • Measure.dirac x + ENNReal.ofReal (1 - (t : ℝ)) • Measure.dirac y, by
    constructor
    simp [total_weights]⟩

theorem blend_value [MeasurableSingletonClass Q] {x y : Q} (ne : x ≠ y) (t : I) :
    (blend x y t : Measure Q) {x} = ENNReal.ofReal t := by
  simp [blend,Measure.dirac_apply',ne.symm]

theorem blend_inj [MeasurableSingletonClass Q] {x y : Q} (ne : x ≠ y) :
    Function.Injective (blend x y) := by
  intro t s he
  have h := congrArg (fun μ : ProbabilityMeasure Q => (μ : Measure Q) {x}) he
  change (blend x y t : Measure Q) {x} = (blend x y s : Measure Q) {x} at h
  rw [blend_value ne,blend_value ne] at h
  apply Subtype.ext
  exact (ENNReal.ofReal_eq_ofReal_iff t.property.1 s.property.1).mp h

theorem push_blend {r : Q → Q} (hr : Measurable r) {x y : Q} (same : r x = r y) (t : I) :
    push hr (blend x y t) = pointMass (r y) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map r (ENNReal.ofReal t • Measure.dirac x +
    ENNReal.ofReal (1 - (t : ℝ)) • Measure.dirac y) = Measure.dirac (r y)
  rw [Measure.map_add _ _ hr,Measure.map_smul _ hr.aemeasurable,Measure.map_smul _ hr.aemeasurable, Measure.map_dirac' hr,
    Measure.map_dirac' hr,same,← add_smul,total_weights,one_smul]

variable [TopologicalSpace Q] [OpensMeasurableSpace Q] [MeasurableSingletonClass Q]

theorem point_cont : Continuous (pointMass (Q := Q)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simpa [pointMass] using g.continuous.tendsto x

theorem blend_integral (x y : Q) (g : BoundedContinuousFunction Q ℝ) (t : I) :
    (∫ u, g u ∂(blend x y t : Measure Q)) = (t : ℝ) * g x + (1 - (t : ℝ)) * g y := by
  let a := ENNReal.ofReal t
  let b := ENNReal.ofReal (1 - (t : ℝ))
  have h1 : Integrable g (a • Measure.dirac x) :=
    (g.integrable (Measure.dirac x)).smul_measure (ENNReal.ofReal_ne_top)
  have h2 : Integrable g (b • Measure.dirac y) :=
    (g.integrable (Measure.dirac y)).smul_measure (ENNReal.ofReal_ne_top)
  change (∫ u, g u ∂(a • Measure.dirac x + b • Measure.dirac y)) = _
  rw [integral_add_measure h1 h2,integral_smul_measure,integral_smul_measure]
  simp [a,b,ENNReal.toReal_ofReal t.property.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2)]

theorem blend_cont (x y : Q) : Continuous (blend x y) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simp only [blend_integral]
  exact ((continuous_subtypeVal.mul continuous_const).add
    ((continuous_const.sub continuous_subtypeVal).mul continuous_const)).tendsto t

end Marked
