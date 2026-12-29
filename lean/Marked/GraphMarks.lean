import Marked.Tags
import Marked.Clique
import Marked.Labels

open Set MeasureTheory Marked.Tag

namespace Marked.Cube

def valid (g : Graph) : Set (Record Box) :=
  {a | if a.1.val = 0 then a.2.2.2 = a.2.1 ⊓ a.2.2.1
       else if a.1.val = 1 then a.2.2.2 = a.2.1 ⊔ a.2.2.1
       else a.2.1 = a.2.2.1 ∧ a.2.1 = a.2.2.2 ∧
         a.2.1 ∈ clique (if a.1.val = 2 then g else g.comp)}

noncomputable def graphMark (μ : ProbabilityMeasure Box) (g : Graph) : Set (ProbabilityMeasure Box) :=
  tag μ '' valid g

variable {r : Box → Box} {μ : ProbabilityMeasure Box} {g d : Graph}

lemma maps_records :
    MapsTo (act r) (valid g) (valid d) ↔ PreservesGraphs g d r := by
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro x y
      exact @h (0,x,y,x ⊓ y) (by exact rfl)
    · intro x y
      exact @h (1,x,y,x ⊔ y) (by exact rfl)
    · intro x hx
      have e := @h (2,x,x,x) ⟨rfl,rfl,hx⟩
      change r x = r x ∧ r x = r x ∧ r x ∈ clique d at e
      exact e.2.2
    · intro x hx
      have e := @h (3,x,x,x) ⟨rfl,rfl,hx⟩
      change r x = r x ∧ r x = r x ∧ r x ∈ clique d.comp at e
      exact e.2.2
  · rintro ⟨⟨hi,hs⟩,hp,hn⟩ ⟨i,x,y,z⟩ h
    fin_cases i
    · change z = x ⊓ y at h
      exact (congrArg r h).trans (hi _ _)
    · change z = x ⊔ y at h
      exact (congrArg r h).trans (hs _ _)
    · change x = y ∧ x = z ∧ x ∈ clique g at h
      exact ⟨congrArg r h.1,congrArg r h.2.1,hp h.2.2⟩
    · change x = y ∧ x = z ∧ x ∈ clique g.comp at h
      exact ⟨congrArg r h.1,congrArg r h.2.1,hn h.2.2⟩

variable [NullSingletonClass (μ : Measure Box)]

theorem tag_criterion (pr : MeasurePreserving r (μ : Measure Box) (μ : Measure Box)) :
    MapsTo (push pr.measurable) (graphMark μ g) (graphMark μ d) ↔ PreservesGraphs g d r := by
  rw [← maps_records]
  constructor
  · intro h a ha
    have e := h (mem_image_of_mem (tag μ) ha)
    rw [push_tag pr] at e
    exact (recover μ).mem_set_image.mp e
  · rintro h _ ⟨a,ha,rfl⟩
    rw [push_tag pr]
    exact mem_image_of_mem _ (h ha)

theorem graph_recovery (u : Uniform (μ : Measure Box))
    (pr : MeasurePreserving r (μ : Measure Box) (μ : Measure Box))
    (cr : Continuous r) (sr : Function.Surjective r) :
    MapsTo (push pr.measurable) (graphMark μ g) (graphMark μ d) ↔
      ∃! b, Induced d g b ∧ r = pull b := by
  rw [tag_criterion pr]
  constructor
  · exact recover_graph u pr cr sr
  · rintro ⟨b,⟨e,h⟩,_⟩
    rw [h]
    exact (induced_iff e.1).mpr e

theorem graph_mark_inj (μ : ProbabilityMeasure Box) [NullSingletonClass (μ : Measure Box)] :
    Function.Injective (graphMark μ) := by
  intro g d he
  apply same_graph
  have eq (a : Record Box) : a ∈ valid g ↔ a ∈ valid d := by
    rw [← (recover μ).mem_set_image, ← (recover μ).mem_set_image (s := valid d)]
    exact Set.ext_iff.mp he (tag μ a)
  ext x
  have h := eq (2,x,x,x)
  change (x = x ∧ x = x ∧ x ∈ clique g) ↔ (x = x ∧ x = x ∧ x ∈ clique d) at h
  simpa using h

theorem chart_graph {D E : Type*} [TopologicalSpace D] [TopologicalSpace E]
    (u : Uniform (μ : Measure Box)) (pr : MeasurePreserving r (μ : Measure Box) (μ : Measure Box))
    (cr : Continuous r) (sr : Function.Surjective r)
    (P : Chart (graphMark μ g) D) (W : Chart (graphMark μ d) E) :
    (∃ J, LabelMap P W pr.measurable J) ↔ ∃! b, Induced d g b ∧ r = pull b := by
  rw [← graph_recovery u pr cr sr]
  exact ⟨fun ⟨_,h⟩ => maps_marks h,chart_lift P W _⟩

end Marked.Cube
