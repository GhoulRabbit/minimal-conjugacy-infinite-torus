import Marked.Patches

open Set Filter Topology MeasureTheory
open scoped unitInterval

namespace Marked

variable {X Y D E Z G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace Z]
    {S : System X} {T : System Y} {A : System Z} {B : Frame A G}
    {R : Recording S Z D} {U : Recording T Z E} {f : X → Y} {x : X}
    {d p q : ℤ} {g : G}
    {Q : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {K L : Set (ProbabilityMeasure Q)} {P : Chart K D} {W : Chart L E}
    {C : ℕ → Type*} [∀ j, Fintype (C j)] {loc : ∀ j, C j → Q}
    {s : ∀ j, Equiv.Perm (C j)}

/-- The geometric input at an exceptional visit. The source can approach
any prescribed limiting label via regular points. At these points the
target coordinate is known exactly by equivariance of the finite grid. -/
structure Experiment (V : Patch R f E x) (U : Recording T Z E) (P : Chart K D)
    (W : Chart L E) (loc : ∀ j, C j → Q) (s : ∀ j, Equiv.Perm (C j)) where
  time : ℤ
  read : ∀ z, U.label time (V.target z) = z
  select : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a : ∀ n, Weights (C (φ n)), ∀ μ,
    Tendsto (fun n => atomic (loc (φ n)) (a n)) atTop (𝓝 μ) →
    ∀ u v, ∃ t : ℕ → X, Tendsto t atTop (𝓝 (V.put (P.q μ u v))) ∧
      ∀ n, U.label time (f (t n)) =
        W.q (atomic (fun i => loc (φ n) (s (φ n) i)) (a n)) u v

theorem exact_test {V : Patch R f E x} (hf : Continuous f)
    (b : Experiment V U P W loc s) : Reads P W V.map loc s := by
  intro φ hφ a μ lim u v
  obtain ⟨t,ht,values⟩ := b.select φ hφ a μ lim u v
  have c : Tendsto (fun n => U.label b.time (f (t n))) atTop
      (𝓝 (U.label b.time (f (V.put (P.q μ u v))))) :=
    (((U.label_cont b.time).comp hf).tendsto _).comp ht
  rw [V.formula,b.read] at c
  exact c.congr values

variable [CompactSpace Q] [CompactSpace (ProbabilityMeasure Q)]
    [T2Space D] [T2Space E] [∀ j, Nonempty (C j)] {base : ProbabilityMeasure Q}
    {cells : ∀ j, Cells (base : Measure Q) (C j)}

omit [CompactSpace (ProbabilityMeasure Q)] [T2Space D] in
theorem find_limit (mesh : SmallCells cells loc) (hf : Continuous f)
    {V : Patch R f E x} (b : Experiment V U P W loc s) :
    ∃ r : Q → Q, ∃ rc : Continuous r, Approximates loc s r ∧ MapsTo (push rc.measurable) K L ∧
      MeasurePreserving r (base : Measure Q) (base : Measure Q) := by
  obtain ⟨r,rc,h,_,hm⟩ := limit_of_reads mesh V.map_cont (exact_test hf b)
  exact ⟨r,rc,h,hm,(permutation_iff mesh rc).mp ⟨s,h⟩⟩

/-- Combine the power obstruction and the measure calculation. Inputs are
total minimality, the recording and section axioms, one regular target
fiber, two points in a singular one and the exact-radius experiments. -/
theorem factor_structure [CompactSpace X] [FirstCountableTopology X] [Nonempty X]
    [T2Space Y] [T2Space Z]
    (src : Extension R B) (dst : Extension U B) (mins : TotalMinimal S) (mint : TotalMinimal T)
    (hp : p ≠ 0) (hq : q ≠ 0) (hf : Continuous f) (tracks : Tracks S p T q f)
    (split : ∃ a b, U.base a = U.base b ∧ a ≠ b) (thin : ∃ y, Lone U y)
    (inj : ∀ g, Function.Injective (B.perm g)) (mesh : SmallCells cells loc)
    (P : Chart K D) (W : Chart L E) (perms : G → ∀ j, Equiv.Perm (C j))
    (lab : ∀ a b, Above R U B f a b → ∀ x, ¬Lone R x →
      ∃ V : Patch R f E x, Nonempty (Experiment V U P W loc (perms b))) :
    p = q ∧ Function.Surjective f ∧ (∀ i x, f (S.act i x) = T.act i (f x)) ∧
    ∃ a b, Above R U B f a b ∧ ∃ r, ∃ rc : Continuous r, Approximates loc (perms b) r ∧
      MapsTo (push rc.measurable) K L ∧ MeasurePreserving r (base : Measure Q) (base : Measure Q) ∧
      (∀ x, ContractsAt f x) ∧
      (Function.Injective f ↔ Function.Bijective r ∧ push rc.measurable '' K = L) ∧
      (Function.Injective f ∨ Collapses f) := by
  classical
  obtain ⟨rfl,d,g,ab⟩ := base_rigidity src dst mins mint hp hq hf tracks split
  have onto := hits_everywhere mint hp hf tracks
  obtain ⟨y,hy⟩ := thin
  obtain ⟨z,rfl⟩ := onto y
  refine ⟨rfl,onto,full_time src dst mins hp hf tracks ab hy,d,g,ab,?_⟩
  obtain ⟨w,t,e,ne⟩ := split
  obtain ⟨x,x',eq,diff⟩ := survives R U hp hp hf tracks onto e ne
  have thick : ¬Lone R x := fun h => diff (congrArg f (h x' eq.symm).symm)
  obtain ⟨V,⟨exp⟩⟩ := lab d g ab x thick
  obtain ⟨r,rc,h,hm,pres⟩ := find_limit mesh hf exp
  have surj := grid_onto (cells_dense mesh) h rc
  have one : ∀ {a b}, f b = f a → R.base b = R.base a :=
    fun {_ _} he => reflected_base ab (inj g) he
  have labels : ∀ {a} {F : Patch R f E a}, Experiment F U P W loc (perms g) →
      LabelMap P W rc.measurable F.map :=
    fun {_ _} H => label_of_limit mesh (exact_test hf H) h rc
  have sufficient : Function.Bijective r ∧ push rc.measurable '' K = L → Function.Injective f := by
    rintro ⟨bij,im⟩ b a he
    by_cases ha : Lone R a
    · exact ha _ (one he)
    obtain ⟨F,⟨H⟩⟩ := lab d g ab a ha
    exact patch_inj F (chart_inj (labels H) im (push_bij_inj rc bij)) (one he) he
  have necessary : ¬Collapses f → Function.Bijective r ∧ push rc.measurable '' K = L :=
    fun no => sharp_marks rc (labels exp) surj (fun bad => no (lift_arc V bad))
  refine ⟨r,rc,h,hm,pres,?_,⟨fun fi => necessary (fun c => collapsed_not_injective c fi),
    sufficient⟩,or_iff_not_imp_right.mpr (sufficient ∘ necessary)⟩
  intro a
  by_cases ha : Lone R a
  · exact trivial_contract (fun b hb => ha _ (one hb))
  obtain ⟨F,⟨H⟩⟩ := lab d g ab a ha
  exact lift_contraction F (fun _ he => one he) (contracts_label (labels H) _)

end Marked
