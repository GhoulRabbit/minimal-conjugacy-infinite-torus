import Marked.Contraction
import Marked.Recording

open Filter Set Topology

namespace Marked

variable {I X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {a : I → X} {b : I → Y}

def correspondence (a : I → X) (b : I → Y) : Set (X × Y) :=
  closure (range (fun i => (a i,b i)))

theorem common_sequence [FirstCountableTopology X] [FirstCountableTopology Y]
    {x : X} {y : Y} (h : (x,y) ∈ correspondence a b) :
    ∃ t : ℕ → I, Tendsto (a ∘ t) atTop (𝓝 x) ∧ Tendsto (b ∘ t) atTop (𝓝 y) := by
  obtain ⟨p,m,hp⟩ := mem_closure_iff_seq_limit.mp h
  choose t ht using m
  have e : p = fun n => (a (t n),b (t n)) := (funext ht).symm
  rw [e] at hp
  exact ⟨t,(continuous_fst.tendsto _).comp hp,(continuous_snd.tendsto _).comp hp⟩

theorem base_eq_closed [T2Space Z] {p : X → Z} {q : Y → Z}
    (cp : Continuous p) (cq : Continuous q) (eq : ∀ i, p (a i) = q (b i))
    {x : X} {y : Y} (h : (x,y) ∈ correspondence a b) : p x = q y := by
  have sub : range (fun i => (a i,b i)) ⊆ {z : X × Y | p z.1 = q z.2} := by
    rintro _ ⟨i,rfl⟩
    exact eq i
  exact closure_minimal sub (isClosed_eq (cp.comp continuous_fst)
    (cq.comp continuous_snd)) h

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

theorem extends_dense (da : DenseRange a) (db : DenseRange b)
    (well : ∀ x y z, (x,y) ∈ correspondence a b → (x,z) ∈ correspondence a b → y = z) :
    ∃! f : X → Y, Continuous f ∧ Function.Surjective f ∧ ∀ i, f (a i) = b i := by
  let C := correspondence a b
  let p : C → X := fun z => z.val.1
  let q : C → Y := fun z => z.val.2
  haveI : CompactSpace C := isCompact_iff_compactSpace.mp
    (isClosed_closure (s := range (fun i => (a i,b i)))).isCompact
  have cp : Continuous p := continuous_fst.comp continuous_subtype_val
  have cq : Continuous q := continuous_snd.comp continuous_subtype_val
  have z (i : I) : (a i,b i) ∈ C := subset_closure ⟨i,rfl⟩
  have sp : Function.Surjective p := by
    intro x
    exact da.induction_on (p := fun w => w ∈ range p) x
      (isCompact_range cp).isClosed (fun i => ⟨⟨(a i,b i),z i⟩,rfl⟩)
  obtain ⟨f,cf,hf⟩ := descend cp sp cq (by
    rintro ⟨⟨x,y⟩,h₁⟩ ⟨⟨w,t⟩,h₂⟩ e
    change x = w at e
    subst w
    exact well _ _ _ h₁ h₂)
  have agree (i : I) : f (a i) = b i := hf ⟨(a i,b i),z i⟩
  have sf : Function.Surjective f := by
    intro y
    exact db.induction_on (p := fun w => w ∈ range f) y
      (isCompact_range cf).isClosed (fun i => ⟨a i,agree i⟩)
  refine ⟨f,⟨cf,sf,agree⟩,?_⟩
  rintro g ⟨cg,_,hg⟩
  exact da.equalizer cg cf (funext fun i => (hg i).trans (agree i).symm)

end Marked
