import Marked.Labels

open Set Filter Topology MeasureTheory
open scoped unitInterval

namespace Marked

variable {Q : Type*} [MeasurableSpace Q] [TopologicalSpace Q]
    {D E : Type*} [TopologicalSpace D] [TopologicalSpace E] {K L : Set (ProbabilityMeasure Q)}

/-- Continuous injective parametrization by the whole closed unit interval. -/
def Collapses (J : D → E) : Prop :=
  ∃ a : I → D, Continuous a ∧ Function.Injective a ∧ ∃ z, ∀ t, J (a t) = z

omit [TopologicalSpace Q] in
theorem moved_mark {r : Q → Q} (hr : Measurable r)
    (image : push hr '' K = L) {μ : ProbabilityMeasure Q}
    (pinj : Function.Injective (push hr)) (h : IsMark L (push hr μ)) : IsMark K μ := by
  change push hr μ ∈ L at h
  rw [← image] at h
  exact pinj.mem_set_image.mp h

omit [TopologicalSpace E] in
theorem collapsed_not_injective {J : D → E} (h : Collapses J) : ¬Function.Injective J := by
  obtain ⟨a,_,ha,z,hz⟩ := h
  intro inj
  exact zero_ne_one (ha (inj ((hz 0).trans (hz 1).symm)))

variable [OpensMeasurableSpace Q] [MeasurableSingletonClass Q]
    {P : Chart K D} {U : Chart L E} {r : Q → Q} {hr : Measurable r} {J : D → E}

theorem first_arc (h : LabelMap P U hr J) {x y : Q} (ne : x ≠ y) (same : r x = r y) :
    Collapses J := by
  refine ⟨fun t => P.q (blend x y t) 1 0,?_,?_,U.q (pointMass (r y)) 1 0,?_⟩
  · exact P.cont.comp ((blend_cont x y).prodMk (continuous_const.prodMk continuous_const))
  · intro t s eq
    exact blend_inj ne (((P.same ..).mp eq).1)
  · intro t
    rw [h _ _ _,push_blend hr same]

omit [MeasurableSingletonClass Q] in
theorem second_arc (h : LabelMap P U hr J) {μ : ProbabilityMeasure Q}
    (outside : μ ∉ K) (inside : push hr μ ∈ L) : Collapses J := by
  refine ⟨fun t => P.q μ 0 t,?_,?_,U.q (push hr μ) 0 0,?_⟩
  · exact P.cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  · intro t s eq
    exact ((P.same ..).mp eq).2.2.resolve_right (fun hc => outside hc.2)
  · intro t
    rw [h _ _ _]
    exact (U.same ..).mpr ⟨rfl,rfl,Or.inr ⟨rfl,inside⟩⟩

omit [OpensMeasurableSpace Q] [MeasurableSingletonClass Q] in
theorem push_bij_inj [CompactSpace Q] [T2Space Q] [BorelSpace Q]
    (rc : Continuous r) (bij : Function.Bijective r) :
    Function.Injective (push hr) := by
  let v := Equiv.ofBijective r bij
  let e : Q ≃ₜ Q := Continuous.homeoOfEquivCompactToT2 (f := v) rc
  exact push_inj hr e.symm.continuous.measurable e.symm_apply_apply

omit [OpensMeasurableSpace Q] [MeasurableSingletonClass Q] in
theorem push_bij_surj [CompactSpace Q] [T2Space Q] [BorelSpace Q]
    (rc : Continuous r) (bij : Function.Bijective r) :
    Function.Surjective (push hr) := by
  let v := Equiv.ofBijective r bij
  let e : Q ≃ₜ Q := Continuous.homeoOfEquivCompactToT2 (f := v) rc
  intro μ
  refine ⟨push e.symm.continuous.measurable μ,?_⟩
  rw [push_comp]
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (r ∘ e.symm) (μ : Measure Q) = (μ : Measure Q)
  rw [show r ∘ e.symm = id from funext e.apply_symm_apply,Measure.map_id]

theorem sharp_marks [CompactSpace Q] [T2Space Q] [BorelSpace Q] (rc : Continuous r)
    (h : LabelMap P U hr J) (surj : Function.Surjective r)
    (light : ¬Collapses J) : Function.Bijective r ∧ push hr '' K = L := by
  have ri : Function.Injective r := by
    intro x y eq
    by_contra ne
    exact light (first_arc h ne eq)
  refine ⟨⟨ri,surj⟩,Subset.antisymm (maps_marks h).image_subset ?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := push_bij_surj (hr := hr) rc ⟨ri,surj⟩ y
  refine ⟨x,?_,rfl⟩
  by_contra outside
  exact light (second_arc h outside hy)

omit [MeasurableSingletonClass Q] in
theorem chart_inj (h : LabelMap P U hr J) (image : push hr '' K = L)
    (pinj : Function.Injective (push hr)) : Function.Injective J := by
  intro z w eq
  obtain ⟨μ,u,v,rfl⟩ := P.full z
  obtain ⟨ν,s,t,rfl⟩ := P.full w
  rw [h _ _ _,h _ _ _] at eq
  obtain ⟨he,rfl,ht⟩ := (U.same ..).mp eq
  refine (P.same ..).mpr ⟨pinj he,rfl,?_⟩
  exact ht.imp_right (fun e => ⟨e.1,moved_mark hr image pinj e.2⟩)

theorem label_alternative [CompactSpace Q] [T2Space Q] [BorelSpace Q]
    (h : LabelMap P U hr J) (rc : Continuous r) (surj : Function.Surjective r) :
    Function.Injective J ∨ Collapses J := by
  refine or_iff_not_imp_right.mpr fun light => ?_
  obtain ⟨bij,im⟩ := sharp_marks rc h surj light
  exact chart_inj h im (push_bij_inj rc bij)

end Marked
