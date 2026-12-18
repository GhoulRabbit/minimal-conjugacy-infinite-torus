import Marked.Lattice
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.Pi

open Filter Set Topology MeasureTheory
open scoped unitInterval ENNReal

namespace Marked.Cube

/-- The two cylinder formulas used from product Lebesgue probability. -/
structure Uniform (m : Measure Box) : Prop where
  strict : ∀ (i : ℕ) (t : I), m {x | x i < t} = ENNReal.ofReal t
  weak : ∀ (i : ℕ) (t : I), m {x | x i ≤ t} = ENNReal.ofReal t

def PreservesLattice (r : Box → Box) : Prop :=
  (∀ x y, r (x ⊓ y) = r x ⊓ r y) ∧ (∀ x y, r (x ⊔ y) = r x ⊔ r y)

def pull (b : ℕ → ℕ) (x : Box) : Box := fun i => x (b i)

variable {m : Measure Box} {r : Box → Box}

theorem scalar_identity (u : Uniform m) (mr : MeasurePreserving r m m)
    (i j : ℕ) (g : I → I) (mg : Monotone g) (form : ∀ x, r x i = g (x j)) (t : I) :
    g t = t := by
  apply le_antisymm
  · change (g t : ℝ) ≤ (t : ℝ)
    apply (ENNReal.ofReal_le_ofReal_iff t.property.1).mp
    rw [← u.strict i (g t), ← u.strict j t]
    have hs : MeasurableSet {x : Box | x i < g t} :=
      measurableSet_lt (measurable_pi_apply i) measurable_const
    rw [← mr.measure_preimage hs.nullMeasurableSet]
    apply measure_mono
    intro x hx
    change r x i < g t at hx
    rw [form] at hx
    exact lt_of_not_ge (fun h => not_le_of_gt hx (mg h))
  · change (t : ℝ) ≤ (g t : ℝ)
    apply (ENNReal.ofReal_le_ofReal_iff (g t).property.1).mp
    rw [← u.weak i (g t), ← u.weak j t]
    have hs : MeasurableSet {x : Box | x i ≤ g t} :=
      measurableSet_le (measurable_pi_apply i) measurable_const
    rw [← mr.measure_preimage hs.nullMeasurableSet]
    apply measure_mono
    intro x hx
    change r x i ≤ g t
    rw [form]
    exact mg hx

theorem pull_unique {b c : ℕ → ℕ} (e : pull b = pull c) : b = c := by
  funext i
  have h : ray (c i) (b i) = ray (c i) (c i) :=
    congrFun (congrFun e (ray (c i))) i
  by_contra ne
  simp [ray,ne] at h

theorem pull_embedding {b : ℕ → ℕ} (onto : Function.Surjective (pull b)) :
    Function.Injective b := by
  intro i j eq
  obtain ⟨x,hx⟩ := onto (ray i)
  have e : ray i j = ray i i := by
    rw [← hx]
    simp only [pull,eq]
  by_contra ne
  simp [ray,Ne.symm ne] at e

theorem pull_injective_iff {b : ℕ → ℕ} :
    Function.Injective (pull b) ↔ Function.Surjective b := by
  constructor
  · intro h i
    by_contra! miss
    have e : pull b (ray i) = pull b ⊥ := by
      funext j
      simp [pull,ray,miss]
    have hh := congrFun (h e) i
    simp [ray] at hh
  · intro h x y e
    funext i
    obtain ⟨j,rfl⟩ := h i
    exact congrFun e j

lemma pull_lattice (b : ℕ → ℕ) : PreservesLattice (pull b) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

lemma pull_continuous (b : ℕ → ℕ) : Continuous (pull b) :=
  continuous_pi (fun i => continuous_apply (b i))

/-- A continuous onto lattice map preserving the measure is an injective
choice of input coordinates. No regularity is assumed for its inverse. -/
theorem coordinate_pullback (u : Uniform m) (mr : MeasurePreserving r m m)
    (cr : Continuous r) (sr : Function.Surjective r) (l : PreservesLattice r) :
    ∃! b, Function.Injective b ∧ r = pull b := by
  have each (i : ℕ) : ∃ j : ℕ, ∀ x, r x i = x j := by
    let f := fun x => r x i
    have sf : Function.Surjective f := by
      intro t
      obtain ⟨x,hx⟩ := sr (fun _ => t)
      exact ⟨x,congrFun hx i⟩
    obtain ⟨j,g,_,mg,e⟩ := one_coordinate ((continuous_apply i).comp cr) sf
      (fun x y => congrFun (l.1 x y) i) (fun x y => congrFun (l.2 x y) i)
    exact ⟨j,fun x => (e x).trans (scalar_identity u mr i j g mg e _)⟩
  choose b hb using each
  have h : r = pull b := funext fun x => funext fun i => hb i x
  exact ⟨b,⟨pull_embedding (h ▸ sr),h⟩,fun _ p => pull_unique (p.2.symm.trans h)⟩

end Marked.Cube
