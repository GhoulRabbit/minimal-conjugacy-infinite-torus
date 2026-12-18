import Marked.Lift
import Marked.Structure

open Set Filter Topology MeasureTheory
open scoped unitInterval

namespace Marked

variable {X Y Z D E G Q Ω : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace D] [TopologicalSpace E]
    {S : System X} {T : System Y} {A : System Z} {B : Frame A G}
    {R : Recording S Z D} {U : Recording T Z E} {g : G}
    [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {K L : Set (ProbabilityMeasure Q)} {P : Chart K D} {W : Chart L E}
    {C : ℕ → Type*} [∀ j, Fintype (C j)] {loc : ∀ j, C j → Q}
    {s : ∀ j, Equiv.Perm (C j)}


/-- A complete coordinate on a single fiber. -/
structure Slice (R : Recording S Z D) (z : Z) (i : ℤ) where
  put : D → X
  cont : Continuous put
  base : ∀ a, R.base (put a) = z
  read : ∀ a, R.label i (put a) = a
  write : ∀ y, R.base y = z → put (R.label i y) = y

variable {H : ShellData R U B g P W loc s Ω} {x : X} {f : X → Y} {d : ℤ}

/-- Unshifted exact-radius observations. These hypotheses involve only
the two given recordings and the common regular parameter space. -/
structure Radius (H : ShellData R U B g P W loc s Ω) (x : X) where
  i : ℤ
  left : Slice R (R.base x) i
  right : Slice U (B.perm g (R.base x)) i
  sample : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a : ∀ n, Weights (C (φ n)), ∀ μ,
    Tendsto (fun n => atomic (loc (φ n)) (a n)) atTop (𝓝 μ) →
    ∀ u v, ∃ w : ℕ → Ω, Tendsto (H.src ∘ w) atTop (𝓝 (left.put (P.q μ u v))) ∧
      ∀ n, U.label i (H.dst (w n)) =
        W.q (atomic (fun j => loc (φ n) (s (φ n) j)) (a n)) u v

theorem on_regular (dst : Extension U B) (ab : Above R U B f d g)
    (H : ShellData R U B g P W loc s Ω) (w : Ω) :
    f (H.src w) = T.act d (H.dst w) := by
  apply lone_along (H.lone w) d
  rw [ab,dst.eqv,H.cover]

/-- A given base map has at most one continuous lift. -/
theorem unique_above [T2Space Y] {j : X → Y} (dst : Extension U B)
    (H : ShellData R U B g P W loc s Ω) (cf : Continuous f) (cj : Continuous j)
    (af : Above R U B f d g) (aj : Above R U B j d g) : f = j := by
  apply H.ds.equalizer cf cj
  funext w
  exact (on_regular dst af H w).trans (on_regular dst aj H w).symm

theorem radius_experiment (dst : Extension U B) (V : Radius H x)
    (cf : Continuous f) (ab : Above R U B f d g) :
    ∃ F : Patch R f E x, Nonempty (Experiment F U P W loc s) := by
  let j := V.i - d
  have read : ∀ z, U.label j (T.act d (V.right.put z)) = z := by
    intro z
    unfold j
    rw [U.shift,sub_add_cancel,V.right.read]
  have formula : ∀ z, f (V.left.put z) =
      T.act d (V.right.put (U.label j (f (V.left.put z)))) := by
    intro z
    let y := f (V.left.put z)
    have eq : U.base (T.act (-d) y) = B.perm g (R.base x) := by
      unfold y
      rw [dst.eqv,ab,V.left.base,inverse_times]
    have h := V.right.write _ eq
    rw [U.shift] at h
    change y = T.act d (V.right.put (U.label (V.i + -d) y))
    rw [h,← T.add,add_neg_cancel,T.zero]
  let F : Patch R f E x := {
    time := V.i
    put := V.left.put
    cont := V.left.cont
    get_put := V.left.read
    put_get := V.left.write
    target := T.act d ∘ V.right.put
    emb := Function.LeftInverse.injective (g := U.label j) read
    map := U.label j ∘ f ∘ V.left.put
    map_cont := (U.label_cont j).comp (cf.comp V.left.cont)
    formula := formula }
  refine ⟨F,⟨⟨j,read,?_⟩⟩⟩
  intro φ hφ a μ lim u v
  obtain ⟨w,hw,eval⟩ := V.sample φ hφ a μ lim u v
  refine ⟨H.src ∘ w,hw,?_⟩
  intro n
  unfold j
  rw [Function.comp_apply,on_regular dst ab H,U.shift,sub_add_cancel,eval]

end Marked
