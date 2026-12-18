import Marked.Closure
import Marked.Shells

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

/-- Data on *regular* points before taking the closure. Level zero puts no
condition on a coordinate. Near a singular visit the shell indices diverge,
and each pair of labels uses the same weights, up to finite permutations. -/
structure ShellData (R : Recording S Z D) (U : Recording T Z E) (B : Frame A G)
    (g : G) (P : Chart K D) (W : Chart L E) (loc : ∀ j, C j → Q)
    (s : ∀ j, Equiv.Perm (C j)) (Ω : Type*) where
  src : Ω → X
  dst : Ω → Y
  ds : DenseRange src
  dt : DenseRange dst
  lone : ∀ w, Lone U (dst w)
  cover : ∀ w, B.perm g (R.base (src w)) = U.base (dst w)
  level : ℤ → Ω → ℕ
  visit : ∀ i x, (∀ y z, U.base y = B.perm g (R.base x) →
      U.base z = B.perm g (R.base x) → U.label i y = U.label i z) ∨
    ∀ t : ℕ → Ω, Tendsto (src ∘ t) atTop (𝓝 x) → Tendsto (level i ∘ t) atTop atTop
  finite : ∀ i w, 0 < level i w →
    ∃ (a : Weights (C (level i w) ⊕ C (level i w+1))) (u v : I),
      R.label i (src w) = P.q (atomic (doubleGrid loc (level i w)) a) u v ∧
      U.label i (dst w) =
        W.q (atomic (fun j => doubleGrid loc (level i w) (doublePerm s (level i w) j)) a) u v

variable [FirstCountableTopology X] [FirstCountableTopology Y]

theorem visit_limit (H : ShellData R U B g P W loc s Ω) {x : X} {y : Y} (i : ℤ)
    (pair : (x,y) ∈ correspondence H.src H.dst)
    (cond : ∀ t : ℕ → Ω, Tendsto (H.src ∘ t) atTop (𝓝 x) →
        Tendsto (H.level i ∘ t) atTop atTop) :
    ShellLimit P W loc s (R.label i x) (U.label i y) := by
  obtain ⟨t,l,r⟩ := common_sequence pair
  have high := cond _ l
  obtain ⟨n,hn⟩ := eventually_atTop.mp (high.eventually (eventually_gt_atTop 0))
  let j := fun k => k+n
  have jt : Tendsto j atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k n) tendsto_id
  choose a u v el er using fun k =>
    H.finite i (t (j k)) (hn (j k) (Nat.le_add_left _ _))
  refine ⟨_,high.comp jt,a,u,v,?_,?_⟩
  · exact (((R.label_cont i).tendsto x).comp (l.comp jt)).congr el
  · exact (((U.label_cont i).tendsto y).comp (r.comp jt)).congr er

variable [T2Space Z] [T2Space D] [T2Space E] [CompactSpace Q]
    [CompactSpace (ProbabilityMeasure Q)] [FirstCountableTopology (ProbabilityMeasure Q)]
    {r : Q → Q}

theorem graph_unique (H : ShellData R U B g P W loc s Ω)
    (app : Approximates loc s r) (cr : Continuous r)
    (marks : MapsTo (push cr.measurable) K L)
    {x : X} {y z : Y} (p : (x,y) ∈ correspondence H.src H.dst)
    (q : (x,z) ∈ correspondence H.src H.dst) : y = z := by
  have yy := base_eq_closed ((B.cont g).comp R.base_cont) U.base_cont H.cover p
  have zz := base_eq_closed ((B.cont g).comp R.base_cont) U.base_cont H.cover q
  apply U.detects _ _ (yy.symm.trans zz)
  intro i
  obtain ⟨f,rule⟩ := chart_lift P W cr.measurable marks
  rcases H.visit i x with thin | thick
  · exact thin y z yy.symm zz.symm
  exact (shell_formula app cr rule (visit_limit H i p thick)).trans
    (shell_formula app cr rule (visit_limit H i q thick)).symm

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

/-- Sufficiency. The continuous map and its surjectivity are conclusions. -/
theorem lift_factor (src : Extension R B) (dst : Extension U B)
    (H : ShellData R U B g P W loc s Ω) (app : Approximates loc s r) (cr : Continuous r)
    (marks : MapsTo (push cr.measurable) K L) :
    ∃ f : X → Y, Continuous f ∧ Function.Surjective f ∧ Above R U B f 0 g ∧
      (∀ n x, f (S.act n x) = T.act n (f x)) ∧ ∀ w, f (H.src w) = H.dst w := by
  obtain ⟨f,⟨cf,sf,e⟩,_⟩ := extends_dense H.ds H.dt
    (fun _ _ _ => graph_unique H app cr marks)
  have ab : Above R U B f 0 g := by
    have eq : U.base ∘ f = B.perm g ∘ R.base := by
      apply H.ds.equalizer (U.base_cont.comp cf) ((B.cont g).comp R.base_cont)
      funext i
      exact (congrArg U.base (e i)).trans (H.cover i).symm
    intro x
    rw [A.zero]
    exact congrFun eq x
  refine ⟨f,cf,sf,ab,?_,e⟩
  intro n x
  have eq : f ∘ S.act n = T.act n ∘ f := by
    apply H.ds.equalizer (cf.comp (S.cont n)) ((T.cont n).comp cf)
    funext i
    have thin : Lone U (f (H.src i)) := by rw [e]; exact H.lone i
    exact lone_along thin n _ (above_tracks src dst ab n _)
  exact congrFun eq x

end Marked
