import Marked.Radius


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


variable [∀ j, Nonempty (C j)] {law : ProbabilityMeasure Q}
    {cells : ∀ j, Cells (law : Measure Q) (C j)}
    {f : X → Y} {p q : ℤ} {r : Q → Q}

/-- Geometric data for a pair of systems. All observations are on the
recordings or on their common base. No factor maps enter the data. -/
structure Model (R : Recording S Z D) (U : Recording T Z E) (B : Frame A G)
    (P : Chart K D) (W : Chart L E) (cells : ∀ j, Cells (law : Measure Q) (C j))
    (loc : ∀ j, C j → Q) (Ω : Type*) where
  src : Extension R B
  dst : Extension U B
  mins : TotalMinimal S
  mint : TotalMinimal T
  split : ∃ a b, U.base a = U.base b ∧ a ≠ b
  thin : ∃ y, Lone U y
  inj : ∀ g, Function.Injective (B.perm g)
  mesh : SmallCells cells loc
  perms : G → ∀ j, Equiv.Perm (C j)
  all_perms : Function.Surjective perms
  separate : ∀ (a b : ℤ) (g h : G),
    (∀ x, A.act a (B.perm g (R.base x)) = A.act b (B.perm h (R.base x))) → a = b ∧ g = h
  shells : ∀ g, ShellData R U B g P W loc (perms g) Ω
  radius : ∀ g x, ¬Lone R x → Nonempty (Radius (shells g) x)

/-- The grid limit of the action covered by f. -/
def Realizes (M : Model R U B P W cells loc Ω) (f : X → Y) (r : Q → Q) : Prop :=
  ∃ d g, Above R U B f d g ∧ Approximates loc (M.perms g) r

def Allowed (law : ProbabilityMeasure Q) (K L : Set (ProbabilityMeasure Q)) (r : Q → Q) : Prop :=
  Continuous r ∧ Function.Surjective r ∧
    ∃ pr : MeasurePreserving r (law : Measure Q) (law : Measure Q),
      MapsTo (push pr.measurable) K L

variable (M : Model R U B P W cells loc Ω)

omit [∀ j, Nonempty (C j)] in
theorem realizes_unique {w : Q → Q} (cr : Continuous r) (cw : Continuous w)
    (fr : Realizes M f r) (fw : Realizes M f w) : r = w := by
  obtain ⟨d,g,a,ap⟩ := fr
  obtain ⟨e,h,b,bp⟩ := fw
  obtain ⟨_,rfl⟩ := M.separate d e g h (fun x => (a x).symm.trans (b x))
  exact grid_unique (cells_dense M.mesh) ap bp cr cw

variable [CompactSpace Q] [CompactSpace (ProbabilityMeasure Q)]
    [CompactSpace X] [FirstCountableTopology X] [Nonempty X] [T2Space Y] [T2Space Z]
    [T2Space D] [T2Space E]

theorem model_necessary (hp : p ≠ 0) (hq : q ≠ 0)
    (cf : Continuous f) (tr : Tracks S p T q f) :
    p = q ∧ Function.Surjective f ∧ (∀ i x, f (S.act i x) = T.act i (f x)) ∧
    (∀ x, ContractsAt f x) ∧ (Function.Injective f ∨ Collapses f) ∧
    ∃ r, Realizes M f r ∧ Allowed law K L r ∧
      ∃ cr : Continuous r, (Function.Injective f ↔ Function.Bijective r ∧
        push cr.measurable '' K = L) := by
  have lab : ∀ a b, Above R U B f a b → ∀ x, ¬Lone R x →
      ∃ V : Patch R f E x, Nonempty (Experiment V U P W loc (M.perms b)) := by
    intro a b ab x thick
    obtain ⟨V⟩ := M.radius b x thick
    exact radius_experiment M.dst V cf ab
  obtain ⟨e,sf,comm,d,g,ab,t,ct,app,hm,pr,contract,inj,arc⟩ :=
    factor_structure M.src M.dst M.mins M.mint hp hq cf tr M.split M.thin M.inj
      M.mesh P W M.perms lab
  exact ⟨e,sf,comm,contract,arc,t,⟨d,g,ab,app⟩,
    ⟨ct,grid_onto (cells_dense M.mesh) app ct,pr,hm⟩,ct,inj⟩

variable [CompactSpace Y] [FirstCountableTopology Y] [T2Space X]
    [FirstCountableTopology (ProbabilityMeasure Q)]

omit [Nonempty X] in
theorem model_sufficient (allow : Allowed law K L r) :
    ∃ f : X → Y, Continuous f ∧ Function.Surjective f ∧
      (∀ i x, f (S.act i x) = T.act i (f x)) ∧ Realizes M f r := by
  obtain ⟨cr,_,pr,hm⟩ := allow
  obtain ⟨s₀,app⟩ := (permutation_iff M.mesh cr).mpr pr
  obtain ⟨g,rfl⟩ := M.all_perms s₀
  obtain ⟨J,cJ,sJ,ab,comm,_⟩ := lift_factor M.src M.dst (M.shells g) app cr hm
  exact ⟨J,cJ,sJ,comm,0,g,ab,app⟩

include M in
theorem model_factor_iff (hp : p ≠ 0) (hq : q ≠ 0) :
    (∃ f : X → Y, Continuous f ∧ Function.Surjective f ∧ Tracks S p T q f) ↔
      p = q ∧ ∃ r, Allowed law K L r := by
  constructor
  · rintro ⟨J,cJ,_,tr⟩
    obtain ⟨e,_,_,_,_,w,_,hw,_⟩ := model_necessary M hp hq cJ tr
    exact ⟨e,w,hw⟩
  · rintro ⟨rfl,w,hw⟩
    obtain ⟨J,cJ,sJ,comm,_⟩ := model_sufficient M hw
    exact ⟨J,cJ,sJ,fun x k => comm (p*k) x⟩

end Marked
