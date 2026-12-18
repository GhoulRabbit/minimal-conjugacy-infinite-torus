import Marked.Readings
import Marked.Interpolation

open Set Filter Topology MeasureTheory
open scoped unitInterval

namespace Marked

variable {D E X : Type*} [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace X]

/-- Explicit homotopy on the subspace of the point inverse at J z.
The same contracting point is fixed at all times. -/
def ContractsAt (J : D → E) (z : D) : Prop :=
  ∃ H : I × {x : D // J x = J z} → D, Continuous H ∧
    (∀ t x, J (H (t,x)) = J z) ∧ (∀ x, H (0,x) = x.val) ∧
    (∀ x, H (1,x) = z) ∧ (∀ t, H (t,⟨z,rfl⟩) = z)

theorem descend [CompactSpace X] [T2Space D] {p : X → D} {f : X → E} (cp : Continuous p)
    (sp : Function.Surjective p) (cf : Continuous f)
    (well : ∀ x y, p x = p y → f x = f y) :
    ∃ h : D → E, Continuous h ∧ ∀ x, h (p x) = f x := by
  obtain ⟨a,ha⟩ := sp.hasRightInverse
  have e : ∀ x, f (a (p x)) = f x := fun x => well _ _ (ha _)
  refine ⟨fun z => f (a z),?_,e⟩
  rw [(cp.isClosedMap.isQuotientMap cp sp).continuous_iff]
  exact (show (fun z => f (a z)) ∘ p = f from funext e).symm ▸ cf

variable {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {K L : Set (ProbabilityMeasure Q)} {P : Chart K D} {U : Chart L E} {J : D → E}
    {r : Q → Q} {hr : Measurable r}

theorem moving_labels [CompactSpace (ProbabilityMeasure Q)] [T2Space D] (P : Chart K D)
    (ν : ProbabilityMeasure Q) (w : I) :
    ∃ H : I × D → D, Continuous H ∧ ∀ t μ u v, H (t,P.q μ u v) =
      P.q (mix μ ν (late t)) u (slide v w (early t)) := by
  let p := fun x : I × ProbabilityMeasure Q × I × I => (x.1,P.q x.2.1 x.2.2.1 x.2.2.2)
  let f := fun x : I × ProbabilityMeasure Q × I × I =>
    P.q (mix x.2.1 ν (late x.1)) x.2.2.1 (slide x.2.2.2 w (early x.1))
  have cp : Continuous p := continuous_fst.prodMk (P.cont.comp continuous_snd)
  have sp : Function.Surjective p := by
    rintro ⟨t,z⟩
    obtain ⟨μ,u,v,rfl⟩ := P.full z
    exact ⟨(t,μ,u,v),rfl⟩
  have cf : Continuous f := by
    have c₁ : Continuous (fun x : I × ProbabilityMeasure Q × I × I =>
        mix x.2.1 ν (late x.1)) :=
      (mix_cont ν).comp ((late_cont.comp continuous_fst).prodMk continuous_snd.fst)
    have c₂ : Continuous (fun x : I × ProbabilityMeasure Q × I × I =>
        slide x.2.2.2 w (early x.1)) :=
      (slide_cont w).comp ((early_cont.comp continuous_fst).prodMk continuous_snd.snd.snd)
    exact P.cont.comp (c₁.prodMk (continuous_snd.snd.fst.prodMk c₂))
  have well : ∀ x y, p x = p y → f x = f y := by
    rintro ⟨t,μ,u,v⟩ ⟨s,η,a,b⟩ h
    change (t,P.q μ u v) = (s,P.q η a b) at h
    obtain ⟨rfl,eq⟩ := Prod.mk.inj h
    obtain ⟨rfl,rfl,hv⟩ := (P.same ..).mp eq
    change P.q (mix μ ν (late t)) u (slide v w (early t)) =
      P.q (mix μ ν (late t)) u (slide b w (early t))
    rcases hv with rfl | hv
    · rfl
    rcases stages t with h₁ | h₂
    · rw [h₁,mix_zero]
      exact (P.same ..).mpr ⟨rfl,rfl,Or.inr hv⟩
    · rw [h₂,slide_one,slide_one]
  obtain ⟨H,cH,h⟩ := descend cp sp cf well
  exact ⟨H,cH,fun t μ u v => h (t,μ,u,v)⟩

/-- The formula covers both positive target radii and the collapsed target slice. -/
theorem contracts_label [CompactSpace (ProbabilityMeasure Q)] [T2Space D]
    (h : LabelMap P U hr J) (z : D) : ContractsAt J z := by
  obtain ⟨ν,b,w,rfl⟩ := P.full z
  obtain ⟨H,cH,hH⟩ := moving_labels P ν w
  refine ⟨fun x => H (x.1,x.2.val),cH.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)),?_,?_,?_,?_⟩
  · rintro t ⟨x,hx⟩
    obtain ⟨μ,u,v,rfl⟩ := P.full x
    rw [h _ _ _,h _ _ _] at hx
    obtain ⟨he,rfl,hv⟩ := (U.same ..).mp hx
    change J (H (t,P.q μ u v)) = J (P.q ν u w)
    rw [hH,h _ _ _,h _ _ _,push_mix hr,he,mix_self]
    refine (U.same ..).mpr ⟨rfl,rfl,?_⟩
    rw [he] at hv
    rcases hv with rfl | hm
    · exact Or.inl (slide_self _ _)
    · exact Or.inr hm
  · rintro ⟨x,_⟩
    obtain ⟨μ,u,v,rfl⟩ := P.full x
    change H (0,P.q μ u v) = P.q μ u v
    rw [hH,stages_zero.1,stages_zero.2,mix_zero,slide_zero]
  · rintro ⟨x,hx⟩
    obtain ⟨μ,u,v,rfl⟩ := P.full x
    rw [h _ _ _,h _ _ _] at hx
    have hu := ((U.same ..).mp hx).2.1
    change H (1,P.q μ u v) = P.q ν b w
    rw [hH,stages_one.1,stages_one.2,mix_one,slide_one,hu]
  · intro t
    change H (t,P.q ν b w) = P.q ν b w
    rw [hH,mix_self,slide_self]

end Marked
