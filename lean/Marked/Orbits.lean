import Marked.Partition
import Mathlib.Tactic.Ring

open Set

namespace Marked

/-- The homeomorphism written as an action of the integers. -/
structure System (X : Type*) [TopologicalSpace X] where
  act : ℤ → X → X
  zero : ∀ x, act 0 x = x
  add : ∀ m n x, act (m+n) x = act m (act n x)
  cont : ∀ n, Continuous (act n)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : System X} {B : System Y} {p q : ℤ} {J : X ≃ₜ Y}

def Free (A : System X) : Prop := ∀ x, Function.Injective (fun n => A.act n x)

def Intertwines (A : System X) (p : ℤ) (B : System Y) (q : ℤ) (J : X ≃ₜ Y) :=
  ∀ x, J (A.act p x) = B.act q (J x)

def IntoOrbits (A : System X) (p : ℤ) (B : System Y) (q : ℤ) (J : X ≃ₜ Y) :=
  ∀ x (m : ℤ), ∃ n : ℤ, J (A.act (p*m) x) = B.act (q*n) (J x)

def OntoOrbits (A : System X) (p : ℤ) (B : System Y) (q : ℤ) (J : X ≃ₜ Y) :=
  IntoOrbits A p B q J ∧ IntoOrbits B q A p J.symm

theorem inverse_times (A : System X) (n : ℤ) (x : X) : A.act (-n) (A.act n x) = x := by
  rw [← A.add, neg_add_cancel, A.zero]

theorem inverse_conjugacy (h : Intertwines A p B q J) :
    Intertwines B q A p J.symm := by
  intro y
  apply J.injective
  rw [J.apply_symm_apply, h, J.apply_symm_apply]

theorem negate_times (h : Intertwines A p B q J) :
    Intertwines A (-p) B (-q) J := by
  intro x
  have t := h (A.act (-p) x)
  rw [← A.add, add_neg_cancel, A.zero] at t
  exact (congrArg (B.act (-q)) t).trans (inverse_times B q _) |>.symm

theorem multiply_times (h : Intertwines A p B q J) (n : ℤ) :
    Intertwines A (p*n) B (q*n) J := by
  induction n using Int.induction_on with
  | zero =>
    intro x
    rw [mul_zero, mul_zero, A.zero, B.zero]
  | succ i ih =>
    intro x
    rw [mul_add, mul_add, mul_one, mul_one, A.add, B.add, ih, h]
  | pred i ih =>
    intro x
    rw [mul_sub, mul_sub, mul_one, mul_one, sub_eq_add_neg, sub_eq_add_neg,
      A.add, B.add, ih, negate_times h]

theorem constant_time [PathConnectedSpace X] [T2Space Y] (hq : q ≠ 0) (free : Free B)
    (h : IntoOrbits A p B q J) : ∃ n : ℤ, Intertwines A p B (q*n) J := by
  let F := fun n : ℤ => {x | J (A.act p x) = B.act (q*n) (J x)}
  have closed : ∀ n, IsClosed (F n) := fun n =>
    isClosed_eq (J.continuous.comp (A.cont p)) ((B.cont (q*n)).comp J.continuous)
  have cover : ∀ x, ∃ n, x ∈ F n := by
    intro x
    obtain ⟨n, hn⟩ := h x 1
    rw [mul_one] at hn
    exact ⟨n, hn⟩
  have unique : ∀ x i j, x ∈ F i → x ∈ F j → i = j := by
    intro x i j hi hj
    exact mul_left_cancel₀ hq (free (J x) (Eq.trans (Eq.symm hi) hj))
  exact partition_constant F closed cover unique

theorem into_of_multiplier {n : ℤ} (h : Intertwines A p B (q*n) J) :
    IntoOrbits A p B q J := by
  intro x m
  refine ⟨n*m, ?_⟩
  rw [← mul_assoc q n m]
  exact multiply_times h m x

theorem nonzero_time [Nonempty X] (hp : p ≠ 0) (free : Free A)
    (h : Intertwines A p B q J) : q ≠ 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  intro hq
  have e := h x
  rw [hq, B.zero] at e
  exact hp (free x ((J.injective e).trans (A.zero x).symm))

/-- For an onto orbit map, a single step of the target is attained on the
orbit of one source point. This forces the constant multiplier to be a unit. -/
theorem orbit_flip [PathConnectedSpace X] [T2Space Y] (hq : q ≠ 0) (free : Free B)
    (h : OntoOrbits A p B q J) : Intertwines A p B q J ∨ Intertwines A p B (-q) J := by
  obtain ⟨n, hn⟩ := constant_time hq free h.1
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨m, hm⟩ := h.2 (J x) 1
  rw [mul_one, J.symm_apply_apply] at hm
  have h' := congrArg J hm
  rw [J.apply_symm_apply, multiply_times hn m, mul_assoc] at h'
  have hun : 1 = n*m := mul_left_cancel₀ hq (by rw [mul_one]; exact free (J x) h')
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hun.symm with rfl | rfl
  · left
    simpa only [mul_one] using hn
  · right
    simpa only [mul_neg_one] using hn

theorem onto_of_conjugacy (h : Intertwines A p B q J) : OntoOrbits A p B q J := by
  refine ⟨?_, ?_⟩
  · exact fun _ k => ⟨k, multiply_times h k _⟩
  · exact fun _ k => ⟨k, multiply_times (inverse_conjugacy h) k _⟩

theorem onto_of_flip (h : Intertwines A p B (-q) J) : OntoOrbits A p B q J := by
  constructor
  · intro x k
    refine ⟨-k, ?_⟩
    rw [mul_neg, ← neg_mul]
    exact multiply_times h k x
  · intro y k
    refine ⟨-k, ?_⟩
    have t := multiply_times (inverse_conjugacy h) (-k) y
    rw [neg_mul_neg] at t
    exact t

end Marked
