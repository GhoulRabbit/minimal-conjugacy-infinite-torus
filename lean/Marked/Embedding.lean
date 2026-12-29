import Marked.GraphMarks
import Marked.Lebesgue
import Marked.Structure

open Set MeasureTheory

namespace Marked.Cube

noncomputable abbrev Mark (g : Graph) := graphMark productLaw g

def Admissible (g d : Graph) (r : Box → Box) : Prop :=
  Continuous r ∧ Function.Surjective r ∧
    ∃ p : MeasurePreserving r (productLaw : Measure Box) (productLaw : Measure Box),
      MapsTo (push p.measurable) (Mark g) (Mark d)

variable {g d : Graph} {r : Box → Box} {b : ℕ → ℕ}

theorem admissible_iff : Admissible g d r ↔ ∃! b, Induced d g b ∧ r = pull b := by
  constructor
  · rintro ⟨cr,sr,p,h⟩
    exact (graph_recovery uniform_product p cr sr).mp h
  · intro h
    obtain ⟨b,⟨e,rfl⟩,_⟩ := h
    exact ⟨pull_continuous b,pull_onto e.1,preserves_product e.1,
      (tag_criterion (preserves_product e.1)).mpr ((induced_iff e.1).mpr e)⟩

lemma admissible_of_induced (h : Induced d g b) : Admissible g d (pull b) :=
  admissible_iff.mpr ⟨b,⟨h,rfl⟩,fun _ e => pull_unique e.2.symm⟩

theorem embedding_iff : (∃ r, Admissible g d r) ↔ ∃ b, Induced d g b := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨b,⟨e,_⟩,_⟩ := admissible_iff.mp h
    exact ⟨b,e⟩
  · rintro ⟨b,e⟩
    exact ⟨pull b,admissible_of_induced e⟩

lemma induced_inverse (h : Induced d g b) (bs : Function.Surjective b) :
    ∃ c, Induced g d c ∧ Function.LeftInverse c b ∧ Function.RightInverse c b := by
  let e := Equiv.ofBijective b ⟨h.1,bs⟩
  refine ⟨e.symm,⟨e.symm.injective,?_⟩,e.symm_apply_apply,e.apply_symm_apply⟩
  intro i j
  have q := (h.2 (e.symm i) (e.symm j)).symm
  change g.adj (e (e.symm i)) (e (e.symm j)) ↔ _ at q
  simpa using q

theorem iso_iff :
    (∃ r, Admissible g d r ∧ Function.Injective r) ↔ ∃ b, Induced d g b ∧ Function.Surjective b := by
  constructor
  · rintro ⟨r,h,ri⟩
    obtain ⟨b,⟨e,rfl⟩,_⟩ := admissible_iff.mp h
    exact ⟨b,e,pull_injective_iff.mp ri⟩
  · rintro ⟨b,e,s⟩
    exact ⟨pull b,admissible_of_induced e,pull_injective_iff.mpr s⟩

theorem iso_image (a : Admissible g d r) (ri : Function.Injective r) {mr : Measurable r} :
    push mr '' Mark g = Mark d := by
  obtain ⟨b,⟨e,rfl⟩,_⟩ := admissible_iff.mp a
  obtain ⟨c,h,cb,_⟩ := induced_inverse e (pull_injective_iff.mp ri)
  obtain ⟨_,_,pr,ma⟩ := a
  obtain ⟨_,_,ps,mb⟩ := admissible_of_induced h
  refine Subset.antisymm ma.image_subset ?_
  intro μ hμ
  refine ⟨_,mb hμ,?_⟩
  rw [push_comp]
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (pull b ∘ pull c) (μ : Measure Box) = (μ : Measure Box)
  rw [reverse_composition,show c ∘ b = id from funext cb,show pull id = id from rfl,Measure.map_id]

noncomputable local instance boxMetric : MetricSpace Box :=
  TopologicalSpace.metrizableSpaceMetric Box

variable {A : ℕ → Type*} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    {loc : ∀ j, A j → Box} {C : ∀ j, Cells (productLaw : Measure Box) (A j)}
    {D E : Type*} [TopologicalSpace D] [TopologicalSpace E] [T2Space D] [T2Space E]

/-- The continuous label test at exact radii is equivalent to induced
embeddability, for any system of sufficiently fine equal-mass cells. -/
theorem graph_read_iff {hBox : CompactSpace (ProbabilityMeasure Box)}
    (mesh : SmallCells C loc) (P : Chart (Mark g) D) (U : Chart (Mark d) E) :
    (∃ s J, Continuous J ∧ Reads P U J loc s) ↔ ∃ b, Induced d g b := by
  let : CompactSpace (ProbabilityMeasure Box) := hBox
  rw [← embedding_iff]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨r,rc,app,hm⟩ := (read_iff mesh P U s).mp h
    exact ⟨r,rc,grid_onto (cells_dense mesh) app rc,(permutation_iff mesh rc).mp ⟨s,app⟩,hm⟩
  · rintro ⟨r,rc,_,pr,hm⟩
    obtain ⟨s,app⟩ := (permutation_iff mesh rc).mpr pr
    exact ⟨s,(read_iff mesh P U s).mpr ⟨r,rc,app,hm⟩⟩

end Marked.Cube
