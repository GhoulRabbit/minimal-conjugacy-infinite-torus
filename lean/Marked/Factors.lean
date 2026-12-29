import Marked.Recording

open Set Filter Topology

namespace Marked

variable {X Y Z D E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace D] [TopologicalSpace E]
    {S : System X} {T : System Y} {p q : ℤ} {f : X → Y}

def TotalMinimal (S : System X) : Prop :=
  ∀ p : ℤ, p ≠ 0 → ∀ x, DenseRange (fun n : ℤ => S.act (p*n) x)

def Tracks (S : System X) (p : ℤ) (T : System Y) (q : ℤ) (f : X → Y) : Prop :=
  ∀ x k, f (S.act (p*k) x) = T.act (q*k) (f x)

def OrbitMap (S : System X) (p : ℤ) (T : System Y) (q : ℤ) (f : X → Y) : Prop :=
  ∀ x k, ∃ j, f (S.act (p*k) x) = T.act (q*j) (f x)

theorem commute_times (S : System X) (a b : ℤ) (x : X) :
    S.act a (S.act b x) = S.act b (S.act a x) := by
  rw [← S.add, add_comm, S.add]

theorem shift_injective (S : System X) (a : ℤ) : Function.Injective (S.act a) :=
  Function.LeftInverse.injective (g := S.act (-a)) (inverse_times S a)

theorem all_steps (h : ∀ x, f (S.act p x) = T.act q (f x)) :
    Tracks S p T q f := by
  have inv : ∀ x, f (S.act (-p) x) = T.act (-q) (f x) := by
    intro x
    apply shift_injective T q
    rw [← h, ← S.add, ← T.add, add_neg_cancel, add_neg_cancel, S.zero, T.zero]
  intro x n
  induction n using Int.induction_on generalizing x with
  | zero => rw [mul_zero, mul_zero, S.zero, T.zero]
  | succ i ih => rw [mul_add, mul_add, mul_one, mul_one, S.add, T.add, ih, h]
  | pred i ih =>
    rw [mul_sub, mul_sub, mul_one, mul_one, sub_eq_add_neg, sub_eq_add_neg,
      S.add, T.add, ih, inv]

theorem orbit_time [PathConnectedSpace X] [T2Space Y] (hq : q ≠ 0)
    (free : Free T) (hf : Continuous f) (h : OrbitMap S p T q f) :
    ∃ n, Tracks S p T (q*n) f := by
  let F := fun n : ℤ => {x | f (S.act p x) = T.act (q*n) (f x)}
  have closed : ∀ n, IsClosed (F n) := fun n =>
    isClosed_eq (hf.comp (S.cont p)) ((T.cont (q*n)).comp hf)
  have cover : ∀ x, ∃ n, x ∈ F n := by
    intro x
    obtain ⟨n, hn⟩ := h x 1
    rw [mul_one] at hn
    exact ⟨n, hn⟩
  have unique : ∀ x i j, x ∈ F i → x ∈ F j → i = j := by
    intro x i j hi hj
    exact mul_left_cancel₀ hq (free (f x) (Eq.trans (Eq.symm hi) hj))
  obtain ⟨n,hn⟩ := partition_constant F closed cover unique
  exact ⟨n, all_steps hn⟩

theorem genuine_time [T2Space Y] (mins : TotalMinimal S) (hp : p ≠ 0)
    (hf : Continuous f) (h : Tracks S p T q f) {x y : X} (diff : f x ≠ f y) : q ≠ 0 := by
  intro e
  have he : f = fun _ => f x := by
    apply (mins p hp x).equalizer hf continuous_const
    funext n
    change f (S.act (p*n) x) = f x
    rw [h x n, e, zero_mul, T.zero]
  exact diff (congrFun he y).symm

theorem hits_everywhere [CompactSpace X] [Nonempty X] [T2Space Y]
    (mint : TotalMinimal T) (hq : q ≠ 0)
    (hf : Continuous f) (h : Tracks S p T q f) : Function.Surjective f := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have sub : range (fun n => T.act (q*n) (f x)) ⊆ range f := by
    rintro _ ⟨n,rfl⟩
    exact ⟨_,h x n⟩
  intro y
  exact closure_minimal sub (isCompact_range hf).isClosed (mint q hq (f x) y)

/-- A factor cannot collapse every base fiber. The target has a pair over
the same base point; use compactness on the source return sequence. -/
theorem survives [CompactSpace X] [FirstCountableTopology X]
    [T2Space Z] [T2Space E] (R : Recording S Z D) (U : Recording T Z E)
    (hp : p ≠ 0) (hq : q ≠ 0) (hf : Continuous f) (h : Tracks S p T q f)
    (onto : Function.Surjective f) {a b : Y} (ab : U.base a = U.base b) (ne : a ≠ b) :
    ∃ x y, R.base x = R.base y ∧ f x ≠ f y := by
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,rfl⟩ := onto b
  by_contra! no
  obtain ⟨r,hr,ret⟩ := R.rigid p hp
  let v : ℕ → X × X := fun k => (S.act (p * r k) x, S.act (p * r k) y)
  obtain ⟨⟨u,w⟩,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq v
  have point : ∀ z c, Tendsto (fun k => S.act (p * r (φ k)) z) atTop (𝓝 c) →
      f c = f z ∧ Tendsto (fun k => T.act (q * r (φ k)) (f z)) atTop (𝓝 (f c)) := by
    intro z c hz
    have he : R.base c = R.base z := tendsto_nhds_unique
      ((R.base_cont.tendsto _).comp hz) ((ret z).comp hφ.tendsto_atTop)
    exact ⟨no c z he, ((hf.tendsto _).comp hz).congr' (Eventually.of_forall fun k => h z _)⟩
  obtain ⟨ux,hu⟩ := point x u ((continuous_fst.tendsto _).comp hlim)
  obtain ⟨wy,hw⟩ := point y w ((continuous_snd.tendsto _).comp hlim)
  exact ne (ux.symm.trans ((same_limit (r := r ∘ φ) U ab hq
    (hr.comp hφ.tendsto_atTop) hu hw).trans wy))

end Marked
