import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Basic

open Filter Set Topology
open scoped unitInterval

namespace Marked.Cube

abbrev Box := ℕ → I

noncomputable def ray (i : ℕ) : Box := fun j => if j = i then ⊤ else ⊥

noncomputable def front (n : ℕ) : Box := fun j => if j < n then ⊤ else ⊥

lemma front_lim : Tendsto front atTop (𝓝 ⊤) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j] with n hn
  simp [front,hn]

lemma front_succ (n : ℕ) : front (n+1) = front n ⊔ ray n := by
  funext j
  by_cases h : j = n
  · subst j
    simp [front,ray]
  · simp only [front, ray, Pi.sup_apply, ite_eq_right h, sup_bot_eq, Nat.lt_succ_iff]
    simp only [le_iff_lt_or_eq, or_iff_left h]

variable {f : Box → I}

lemma monotone_of_meets (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y) : Monotone f := by
  intro x y h
  apply le_of_inf_eq
  rw [← hi, inf_eq_left.mpr h]

lemma ray_top (cf : Continuous f) (sf : Function.Surjective f)
    (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) : ∃ i, f (ray i) = ⊤ := by
  have mono := monotone_of_meets hi
  obtain ⟨x,hx⟩ := sf ⊤
  obtain ⟨y,hy⟩ := sf ⊥
  have ht : f ⊤ = ⊤ := le_antisymm le_top (hx ▸ mono (show x ≤ ⊤ from le_top))
  have hb : f ⊥ = ⊥ := le_antisymm (hy ▸ mono (show ⊥ ≤ y from bot_le)) bot_le
  by_contra! bad
  have zero (i : ℕ) : f (ray i) = ⊥ := by
    let c : Box := fun j => if j = i then ⊥ else ⊤
    have h1 : ray i ⊔ c = ⊤ := by
      funext j
      by_cases h : j = i <;> simp [ray,c,h]
    have h2 : ray i ⊓ c = ⊥ := by
      funext j
      by_cases h : j = i <;> simp [ray,c,h]
    have u := hs (ray i) c
    have l := hi (ray i) c
    rw [h1,ht] at u
    rw [h2,hb] at l
    rcases le_total (f (ray i)) (f c) with h | h
    · exact ((inf_eq_left.mpr h).symm.trans l.symm)
    · exact False.elim (bad i ((sup_eq_left.mpr h).symm.trans u.symm))
  have all (n : ℕ) : f (front n) = ⊥ := by
    induction n with
    | zero =>
      have e : front 0 = ⊥ := by funext i; simp [front]
      exact e ▸ hb
    | succ n ih => rw [front_succ, hs, ih, zero, sup_bot_eq]
  have hh : Tendsto (fun n => f (front n)) atTop (𝓝 (f ⊤)) :=
    (cf.tendsto _).comp front_lim
  have zz : Tendsto (fun n => f (front n)) atTop (𝓝 (⊥ : I)) :=
    tendsto_const_nhds.congr (fun n => (all n).symm)
  exact bot_ne_top ((tendsto_nhds_unique zz hh).trans ht)

/-- Continuity rules out dependence on a free ultrafilter of the coordinates. -/
theorem one_coordinate (cf : Continuous f) (sf : Function.Surjective f)
    (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) :
    ∃ i : ℕ, ∃ g : I → I, Continuous g ∧ Monotone g ∧ ∀ x, f x = g (x i) := by
  obtain ⟨i,h⟩ := ray_top cf sf hi hs
  refine ⟨i,fun t => f (fun _ => t),cf.comp (continuous_pi (fun _ => continuous_id)),
    fun _ _ ht => monotone_of_meets hi (fun _ => ht),?_⟩
  intro x
  have e : x ⊓ ray i = (fun _ => x i) ⊓ ray i := by
    funext j
    by_cases hj : j = i <;> simp [ray,hj]
  simpa only [hi,h,inf_top_eq] using congrArg f e

end Marked.Cube
