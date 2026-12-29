import Marked.Mixtures

open Set Filter Topology MeasureTheory
open scoped unitInterval

namespace Marked

variable {Q : Type*} [MeasurableSpace Q] [TopologicalSpace Q] [OpensMeasurableSpace Q]
    {D E : Type*} [TopologicalSpace D] [TopologicalSpace E] {K L : Set (ProbabilityMeasure Q)}

def IsMark (K : Set (ProbabilityMeasure Q)) (μ : ProbabilityMeasure Q) : Prop := μ ∈ K

/-- Normalized scalars range through I=[0,1]. In the article the last scalar
is written as v=2t-1. -/
structure Chart (K : Set (ProbabilityMeasure Q)) (D : Type*) [TopologicalSpace D] where
  q : ProbabilityMeasure Q → I → I → D
  cont : Continuous (fun w : ProbabilityMeasure Q × I × I => q w.1 w.2.1 w.2.2)
  full : ∀ z, ∃ μ u v, q μ u v = z
  same : ∀ μ ν u s v t, q μ u v = q ν s t ↔
               μ = ν ∧ u = s ∧ (v = t ∨ u = 0 ∧ IsMark K μ)

noncomputable def raw (b : ProbabilityMeasure Q → ℝ) (w : ProbabilityMeasure Q × I × I) :
    ProbabilityMeasure Q × I × ℝ :=
  (w.1,w.2.1,((w.2.1 : ℝ) + b w.1) * (2*(w.2.2 : ℝ)-1))

theorem raw_cont {b : ProbabilityMeasure Q → ℝ} (hc : Continuous b) :
    Continuous (raw b) := by
  unfold raw
  fun_prop

omit [TopologicalSpace Q] [OpensMeasurableSpace Q] in
theorem raw_same {b : ProbabilityMeasure Q → ℝ} (nn : ∀ μ, 0 ≤ b μ)
    (vanish : ∀ μ, b μ = 0 ↔ IsMark K μ) (μ ν : ProbabilityMeasure Q) (u s v t : I) :
    raw b (μ,u,v) = raw b (ν,s,t) ↔ μ = ν ∧ u = s ∧ (v = t ∨ u = 0 ∧ IsMark K μ) := by
  simp only [raw,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,e⟩
    refine ⟨rfl,rfl,?_⟩
    by_cases h : (u : ℝ) + b μ = 0
    · right
      have hu := u.property.1
      have hb := nn μ
      refine ⟨Subtype.ext ?_,(vanish _).mp ?_⟩
      · change (u : ℝ) = 0
        linarith
      · linarith
    · apply Or.inl
      have ht := mul_left_cancel₀ h e
      apply Subtype.ext
      linarith
  · rintro ⟨rfl,rfl,ht⟩
    refine ⟨rfl,rfl,?_⟩
    rcases ht with rfl | ⟨rfl,m⟩
    · rfl
    · simp [(vanish μ).mpr m]

/-- The image of the displayed formula, with its subspace topology. -/
noncomputable def standardChart {b : ProbabilityMeasure Q → ℝ} (hc : Continuous b)
    (nn : ∀ μ, 0 ≤ b μ) (vanish : ∀ μ, b μ = 0 ↔ IsMark K μ) :
    Chart K (range (raw b)) where
  q μ u v := ⟨raw b (μ,u,v), ⟨(μ,u,v),rfl⟩⟩
  cont := (raw_cont hc).subtype_mk _
  full z := by
    obtain ⟨⟨μ,u,v⟩,e⟩ := z.property
    exact ⟨μ,u,v,Subtype.ext e⟩
  same μ ν u s v t := by
    constructor
    · intro e
      exact (raw_same nn vanish μ ν u s v t).mp (congrArg Subtype.val e)
    · intro e
      exact Subtype.ext ((raw_same nn vanish μ ν u s v t).mpr e)

variable {P : Chart K D} {U : Chart L E} {r : Q → Q} {hr : Measurable r} {J : D → E}

def LabelMap (P : Chart K D) (U : Chart L E) {r : Q → Q} (hr : Measurable r)
    (J : D → E) := ∀ μ u v, J (P.q μ u v) = U.q (push hr μ) u v

omit [TopologicalSpace Q] [OpensMeasurableSpace Q] in
theorem marked_dirac [MeasurableSingletonClass Q] (A : Set Q) (x : Q) :
    IsMark (pointMass '' A) (pointMass x) ↔ x ∈ A := by
  exact point_inj.mem_set_image

omit [TopologicalSpace Q] [OpensMeasurableSpace Q] in
theorem maps_dirac [MeasurableSingletonClass Q] {A B : Set Q} (hr : Measurable r) :
    MapsTo (push hr) (pointMass '' A) (pointMass '' B) ↔ MapsTo r A B := by
  constructor
  · intro h x hx
    have e := h (mem_image_of_mem pointMass hx)
    rw [push_point] at e
    exact (marked_dirac _ _).mp e
  · rintro h _ ⟨x,hx,rfl⟩
    rw [push_point]
    exact mem_image_of_mem _ (h hx)

theorem maps_marks (h : LabelMap P U hr J) :
    MapsTo (push hr) K L := by
  intro μ hμ
  have he : P.q μ 0 0 = P.q μ 0 1 :=
    (P.same ..).mpr ⟨rfl,rfl,Or.inr ⟨rfl,hμ⟩⟩
  have e := congrArg J he
  rw [h _ _ _,h _ _ _] at e
  exact (((U.same ..).mp e).2.2.resolve_left zero_ne_one).2

theorem chart_lift (P : Chart K D) (U : Chart L E)
    (hr : Measurable r) (hl : MapsTo (push hr) K L) : ∃ J, LabelMap P U hr J := by
  choose μ u v he using P.full
  refine ⟨fun z => U.q (push hr (μ z)) (u z) (v z),?_⟩
  intro ν s t
  obtain ⟨hm,hu,hv⟩ := (P.same ..).mp (he (P.q ν s t))
  refine (U.same ..).mpr ⟨congrArg _ hm,hu,?_⟩
  exact hv.imp_right (fun e => ⟨e.1,hl e.2⟩)

end Marked
