import Marked.Models
import Marked.Embedding

open Set MeasureTheory

namespace Marked.Cube

attribute [local instance] boxMetric

variable {X Y Z D E G Ω : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace D] [TopologicalSpace E]
    {S : System X} {T : System Y} {A : System Z} {B : Frame A G}
    {R : Recording S Z D} {U : Recording T Z E}
    {Γ Δ : Graph} {P : Chart (Mark Γ) D} {W : Chart (Mark Δ) E}
    {C : ℕ → Type*} [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
    {loc : ∀ j, C j → Box} {cells : ∀ j, Cells (productLaw : Measure Box) (C j)}
    (M : Model R U B P W cells loc Ω)
    {hBox : CompactSpace (ProbabilityMeasure Box)}
    [CompactSpace X] [FirstCountableTopology X] [Nonempty X] [T2Space Y] [T2Space Z]
    [T2Space D] [T2Space E] {p q : ℤ} {f : X → Y}

include hBox

/-- Every continuous intertwiner reads a unique induced embedding in the
opposite direction. The map is injective just when that embedding is onto. -/
theorem graph_obstruction (hp : p ≠ 0) (hq : q ≠ 0)
    (cf : Continuous f) (tr : Tracks S p T q f) :
    p = q ∧ Function.Surjective f ∧ (∀ x, ContractsAt f x) ∧
    ∃! b, Induced Δ Γ b ∧ Realizes M f (pull b) ∧
      (Function.Injective f ↔ Function.Surjective b) := by
  let : CompactSpace (ProbabilityMeasure Box) := hBox
  obtain ⟨e,sf,_,ct,_,t,read,allow,cr,inj⟩ := model_necessary M hp hq cf tr
  obtain ⟨b,⟨em,rfl⟩,_⟩ := admissible_iff.mp allow
  refine ⟨e,sf,ct,b,⟨em,read,?_⟩,?_⟩
  · rw [inj,← pull_injective_iff]
    exact ⟨fun h => h.1.1,fun hi => ⟨⟨hi,allow.2.1⟩,iso_image allow hi⟩⟩
  · intro c hc
    exact pull_unique (realizes_unique M (pull_continuous c) cr hc.2.1 read)

variable [CompactSpace Y] [FirstCountableTopology Y] [T2Space X]
    {hFirst : FirstCountableTopology (ProbabilityMeasure Box)}

include hFirst

/-- Each prescribed embedding actually occurs, including its specified
action on the Hilbert cube. -/
theorem graph_realization {b : ℕ → ℕ} (em : Induced Δ Γ b) :
    ∃ f : X → Y, Continuous f ∧ Function.Surjective f ∧
      (∀ n x, f (S.act n x) = T.act n (f x)) ∧ Realizes M f (pull b) ∧
      (Function.Injective f ↔ Function.Surjective b) := by
  let : CompactSpace (ProbabilityMeasure Box) := hBox
  let : FirstCountableTopology (ProbabilityMeasure Box) := hFirst
  obtain ⟨J,cJ,sJ,comm,read⟩ := model_sufficient M (r := pull b) (admissible_of_induced em)
  obtain ⟨_,_,_,a,⟨_,ra,ci⟩,_⟩ := graph_obstruction M (hBox := hBox) one_ne_zero one_ne_zero cJ
    (fun x k => comm (1*k) x)
  have eq := pull_unique (realizes_unique M (pull_continuous a) (pull_continuous b) ra read)
  subst a
  exact ⟨J,cJ,sJ,comm,read,ci⟩

include M in
theorem graph_factor_iff (hp : p ≠ 0) (hq : q ≠ 0) :
    (∃ f : X → Y, Continuous f ∧ Function.Surjective f ∧ Tracks S p T q f) ↔
      p = q ∧ ∃ b, Induced Δ Γ b := by
  let : CompactSpace (ProbabilityMeasure Box) := hBox
  let : FirstCountableTopology (ProbabilityMeasure Box) := hFirst
  rw [model_factor_iff M hp hq]
  exact and_congr_right (fun _ => embedding_iff)

include M in
theorem graph_conjugacy_iff (hp : p ≠ 0) (hq : q ≠ 0) :
    (∃ J : X ≃ₜ Y, Intertwines S p T q J) ↔
      p = q ∧ ∃ b, Induced Δ Γ b ∧ Function.Surjective b := by
  constructor
  · rintro ⟨J,h⟩
    obtain ⟨e,_,_,b,⟨em,_,inj⟩,_⟩ :=
      graph_obstruction M (hBox := hBox) hp hq J.continuous (all_steps h)
    exact ⟨e,b,em,inj.mp J.injective⟩
  · rintro ⟨rfl,b,em,sb⟩
    obtain ⟨J,cJ,sJ,comm,_,inj⟩ := graph_realization M (hBox := hBox) (hFirst := hFirst) em
    let h := Equiv.ofBijective J ⟨inj.mpr sb,sJ⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := h) cJ,comm p⟩

end Marked.Cube
