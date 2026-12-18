import Marked.Factors

open Set Filter Topology

namespace Marked

variable {X Y Z D E G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace D] [TopologicalSpace E]
    {S : System X} {T : System Y} {A : System Z} {p q : ℤ} {f : X → Y}

/-- The simultaneous return condition on one section. In the application
Z is a torus and C is the slice at circle angle zero. -/
structure Frame (A : System Z) (G : Type*) where
  C : Set Z
  many : ∃ x ∈ C, ∃ y ∈ C, x ≠ y
  perm : G → Z → Z
  cont : ∀ g, Continuous (perm g)
  eqv : ∀ g i x, perm g (A.act i x) = A.act i (perm g x)
  pairs : ∀ p q : ℤ, p ≠ 0 → q ≠ 0 → ∀ x ∈ C, ∀ y ∈ C,
    (p ≠ q ∨ ¬ ∃ g, y = perm g x) →
    ∀ a ∈ C, ∀ b ∈ C,
      (a,b) ∈ closure (range fun n : ℤ => (A.act (p*n) x,A.act (q*n) y))

structure Extension (R : Recording S Z D) (B : Frame A G) : Prop where
  eqv : ∀ n x, R.base (S.act n x) = A.act n (R.base x)
  visit : ∀ x y, R.base x = R.base y → x ≠ y → ∃ i, A.act i (R.base x) ∈ B.C

/-- Any continuous single-valued relation along the projected pair orbit
precludes a simultaneous return to two distinct outputs over one input. -/
theorem section_test [CompactSpace X] [T2Space Z] (B : Frame A G)
    (hp : p ≠ 0) (hq : q ≠ 0) {a b : X → Z} (ca : Continuous a) (cb : Continuous b)
    (single : ∀ x y, a x = a y → b x = b y)
    (steps : ∀ x n, a (S.act (p*n) x) = A.act (p*n) (a x) ∧
                     b (S.act (p*n) x) = A.act (q*n) (b x))
    {x : X} (ax : a x ∈ B.C) (bx : b x ∈ B.C) :
    p = q ∧ ∃ g, b x = B.perm g (a x) := by
  classical
  let H := fun z => (a z,b z)
  have closed : IsClosed (range H) := (isCompact_range (ca.prodMk cb)).isClosed
  have sub : range (fun n : ℤ => (A.act (p*n) (a x), A.act (q*n) (b x))) ⊆ range H := by
    rintro _ ⟨n,rfl⟩
    exact ⟨_,Prod.ext (steps x n).1 (steps x n).2⟩
  by_contra bad
  have other : p ≠ q ∨ ¬ ∃ g, b x = B.perm g (a x) :=
    or_iff_not_imp_left.mpr fun he hg => bad ⟨not_not.mp he,hg⟩
  have all := B.pairs p q hp hq _ ax _ bx other
  obtain ⟨u,hu,v,hv,ne⟩ := B.many
  obtain ⟨z,hz⟩ := closure_minimal sub closed (all u hu u hu)
  obtain ⟨w,hw⟩ := closure_minimal sub closed (all u hu v hv)
  have aa : a z = a w := (congrArg Prod.fst hz).trans (congrArg Prod.fst hw).symm
  exact ne ((congrArg Prod.snd hz).symm.trans ((single z w aa).trans (congrArg Prod.snd hw)))

def Above (R : Recording S Z D) (U : Recording T Z E) (B : Frame A G)
    (f : X → Y) (d : ℤ) (g : G) : Prop :=
  ∀ x, U.base (f x) = A.act d (B.perm g (R.base x))

variable {R : Recording S Z D} {U : Recording T Z E} {B : Frame A G}

/-- Project a factor, choose the two visits independently and test the resulting
pair at phase zero. The time shift is the difference of the visit times. -/
theorem base_rigidity [CompactSpace X] [FirstCountableTopology X] [Nonempty X]
    [T2Space Y] [T2Space Z] [T2Space D] [T2Space E]
    (s : Extension R B) (t : Extension U B) (mins : TotalMinimal S) (mint : TotalMinimal T)
    (hp : p ≠ 0) (hq : q ≠ 0) (hf : Continuous f) (h : Tracks S p T q f)
    (split : ∃ a b, U.base a = U.base b ∧ a ≠ b) :
    p = q ∧ ∃ d g, Above R U B f d g := by
  obtain ⟨a,b,ab,ne⟩ := split
  obtain ⟨x,y,e,diff⟩ := survives R U hp hq hf h (hits_everywhere mint hq hf h) ab ne
  obtain ⟨i,hi⟩ := s.visit x y e (fun he => diff (congrArg f he))
  obtain ⟨j,hj⟩ := t.visit (f x) (f y) (carries_base R U hp hq hf h e) diff
  let l := A.act i ∘ R.base
  let r := A.act j ∘ U.base ∘ f
  have cl : Continuous l := (A.cont i).comp R.base_cont
  have cr : Continuous r := (A.cont j).comp (U.base_cont.comp hf)
  have single : ∀ z w, l z = l w → r z = r w := by
    intro z w he
    exact congrArg (A.act j) (carries_base R U hp hq hf h ((shift_injective A i) he))
  have steps : ∀ z n, l (S.act (p*n) z) = A.act (p*n) (l z) ∧
      r (S.act (p*n) z) = A.act (q*n) (r z) := by
    intro z n
    dsimp [l,r]
    rw [s.eqv,h z n,t.eqv,commute_times A i,commute_times A j]
    exact ⟨rfl,rfl⟩
  obtain ⟨ep,g,eg⟩ := section_test B hp hq cl cr single steps (x := x) hi hj
  refine ⟨ep,i-j,g,?_⟩
  have same : r = B.perm g ∘ l := by
    apply (mins p hp x).equalizer cr ((B.cont g).comp cl)
    funext n
    change r (S.act (p*n) x) = B.perm g (l (S.act (p*n) x))
    rw [(steps x n).1,(steps x n).2,eg,B.eqv,ep]
  intro z
  have he : A.act j (U.base (f z)) = B.perm g (A.act i (R.base z)) := congrFun same z
  rw [B.eqv] at he
  apply shift_injective A j
  rw [he, ← A.add, show j+(i-j)=i by omega]

end Marked
