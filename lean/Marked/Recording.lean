import Marked.Orbits
import Mathlib.Topology.Sequences

open Filter Topology Set

namespace Marked

/-- Coordinates of a compact extension. A whole pair of points over the same
base point may differ at finitely many times. They need not have a uniform
bound on the number of such times. -/
structure Recording {X : Type*} [TopologicalSpace X] (S : System X)
    (Z D : Type*) [TopologicalSpace Z] [TopologicalSpace D] where
  base : X → Z
  label : ℤ → X → D
  base_cont : Continuous base
  label_cont : ∀ i, Continuous (label i)
  shift : ∀ i n x, label i (S.act n x) = label (i + n) x
  stable : ∀ x y, base x = base y → ∀ n, base (S.act n x) = base (S.act n y)
  detects : ∀ x y, base x = base y → (∀ i, label i x = label i y) → x = y
  finite : ∀ x y, base x = base y → {i | label i x ≠ label i y}.Finite
  rigid : ∀ q : ℤ, q ≠ 0 → ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
    ∀ x, Tendsto (fun k => base (S.act (q * r k) x)) atTop (𝓝 (base x))

variable {X Y Z W D E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace D] [TopologicalSpace E]
    {S : System X} {T : System Y} {p q : ℤ}

theorem escapes (h : p ≠ 0) (i : ℤ) {A : Set ℤ} (hf : A.Finite) :
    ∀ᶠ k : ℕ in atTop, i + p * k ∉ A := by
  let f : ℕ → ℤ := fun k => i + p * k
  have inj : Function.Injective f := by
    intro j k h'
    have e : (j : ℤ) = (k : ℤ) := mul_left_cancel₀ h (add_left_cancel h')
    exact_mod_cast e
  obtain ⟨m, hm⟩ := (hf.preimage inj.injOn).bddAbove
  filter_upwards [eventually_gt_atTop m] with k hk
  exact fun bad => not_le_of_gt hk (hm (show k ∈ f ⁻¹' A from bad))

theorem same_limit [T2Space Z] [T2Space D] (R : Recording S Z D) {x y a b : X}
    (hxy : R.base x = R.base y) (hp : p ≠ 0) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hx : Tendsto (fun k => S.act (p * r k) x) atTop (𝓝 a))
    (hy : Tendsto (fun k => S.act (p * r k) y) atTop (𝓝 b)) : a = b := by
  apply R.detects
  · apply tendsto_nhds_unique _ (((R.base_cont).tendsto b).comp hy)
    apply (((R.base_cont).tendsto a).comp hx).congr'
    exact Eventually.of_forall fun k => R.stable x y hxy (p * r k)
  intro i
  apply tendsto_nhds_unique _ (((R.label_cont i).tendsto b).comp hy)
  apply (((R.label_cont i).tendsto a).comp hx).congr'
  filter_upwards [hr.eventually (escapes hp i (R.finite x y hxy))] with k hk
  change R.label i (S.act (p * r k) x) = R.label i (S.act (p * r k) y)
  rw [R.shift, R.shift]
  exact not_not.mp hk

/-- Apply compactness along the return sequence of the *target*. Even a
continuous intertwining map preserves the equivalence of having equal base.
Surjectivity and invertibility are not needed for this implication. -/
theorem carries_base [CompactSpace X] [FirstCountableTopology X]
    [T2Space Z] [T2Space W] [T2Space D] (R : Recording S Z D) (U : Recording T W E)
    (hp : p ≠ 0) (hq : q ≠ 0) {f : X → Y} (hf : Continuous f)
    (h : ∀ x n, f (S.act (p * n) x) = T.act (q * n) (f x))
    {x y : X} (hxy : R.base x = R.base y) : U.base (f x) = U.base (f y) := by
  obtain ⟨r, hr, ret⟩ := U.rigid q hq
  let v : ℕ → X × X := fun k => (S.act (p * r k) x, S.act (p * r k) y)
  obtain ⟨⟨a,b⟩, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq v
  have hx : Tendsto (fun k => S.act (p * r (φ k)) x) atTop (𝓝 a) :=
    (continuous_fst.tendsto _).comp hlim
  have hy : Tendsto (fun k => S.act (p * r (φ k)) y) atTop (𝓝 b) :=
    (continuous_snd.tendsto _).comp hlim
  have eq : a = b := same_limit (r := r ∘ φ) R hxy hp (hr.comp hφ.tendsto_atTop) hx hy
  have point : ∀ z c, Tendsto (fun k => S.act (p * r (φ k)) z) atTop (𝓝 c) →
      U.base (f c) = U.base (f z) := by
    intro z c hz
    apply tendsto_nhds_unique _ ((ret (f z)).comp hφ.tendsto_atTop)
    apply (((U.base_cont.comp hf).tendsto c).comp hz).congr'
    exact Eventually.of_forall fun k => congrArg U.base (h z (r (φ k)))
  exact (point x a hx).symm.trans ((congrArg (fun u => U.base (f u)) eq).trans (point y b hy))

theorem carries_iff [CompactSpace X] [FirstCountableTopology X] [CompactSpace Y]
    [FirstCountableTopology Y] [T2Space Z] [T2Space W] [T2Space D] [T2Space E]
    (R : Recording S Z D) (U : Recording T W E) (hp : p ≠ 0) (hq : q ≠ 0)
    {J : X ≃ₜ Y} (h : Intertwines S p T q J) (x y : X) :
    R.base x = R.base y ↔ U.base (J x) = U.base (J y) := by
  constructor
  · exact carries_base R U hp hq J.continuous (fun z k => multiply_times h k z)
  · intro he
    have ht := carries_base U R hq hp J.symm.continuous
      (fun z k => multiply_times (inverse_conjugacy h) k z) he
    simpa only [J.symm_apply_apply] using ht

end Marked
