import Marked.Contraction
import Marked.Arcs
import Marked.OrbitRigidity

open Set Filter Topology MeasureTheory
open scoped unitInterval

namespace Marked

variable {X Y D E Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace Z]
    {S : System X} {T : System Y} {A : System Z} {G : Type*} {B : Frame A G}
    {R : Recording S Z D} {U : Recording T Z E} {f : X → Y} {x : X}
    {d : ℤ} {g : G}

/-- Coordinates at a single exceptional visit. The chart into the target
is only used to compare images of points in the source chart. -/
structure Patch (R : Recording S Z D) (f : X → Y) (E : Type*) [TopologicalSpace E]
    (x : X) where
  time : ℤ
  put : D → X
  cont : Continuous put
  get_put : ∀ z, R.label time (put z) = z
  put_get : ∀ y, R.base y = R.base x → put (R.label time y) = y
  target : E → Y
  emb : Function.Injective target
  map : D → E
  map_cont : Continuous map
  formula : ∀ z, f (put z) = target (map z)

theorem reflected_base (ab : Above R U B f d g) (gi : Function.Injective (B.perm g))
    {x y : X} (eq : f y = f x) : R.base y = R.base x := by
  apply gi
  apply shift_injective A d
  rw [← ab,← ab,eq]

omit [TopologicalSpace Y]

theorem lift_arc (V : Patch R f E x) (arc : Collapses V.map) : Collapses f := by
  obtain ⟨a,ca,ia,y,ha⟩ := arc
  have hi : Function.Injective V.put := Function.LeftInverse.injective V.get_put
  exact ⟨V.put ∘ a,V.cont.comp ca,hi.comp ia,V.target y,
    fun t => by rw [Function.comp_apply,V.formula,ha]⟩

theorem compare_patch (V : Patch R f E x) {y : X}
    (same : R.base y = R.base x) (im : f y = f x) :
    V.map (R.label V.time y) = V.map (R.label V.time x) := by
  apply V.emb
  rw [← V.formula,← V.formula,V.put_get y same,V.put_get x rfl,im]

theorem patch_inj (V : Patch R f E x) (hi : Function.Injective V.map)
    {y : X} (same : R.base y = R.base x) (im : f y = f x) : y = x := by
  have e := congrArg V.put (hi (compare_patch V same im))
  rwa [V.put_get y same,V.put_get x rfl] at e

theorem trivial_contract {x : X} (thin : ∀ y, f y = f x → y = x) :
    ContractsAt f x := by
  exact ⟨fun _ => x,continuous_const,fun _ _ => rfl,fun y => (thin _ y.property).symm,
    fun _ => rfl,fun _ => rfl⟩

theorem lift_contraction (V : Patch R f E x)
    (single : ∀ y, f y = f x → R.base y = R.base x)
    (hc : ContractsAt V.map (R.label V.time x)) : ContractsAt f x := by
  obtain ⟨H,cH,stay,start,finish,fixed⟩ := hc
  let a : {y : X // f y = f x} → {z : D // V.map z = V.map (R.label V.time x)} :=
    fun y => ⟨R.label V.time y.val,compare_patch V (single _ y.property) y.property⟩
  have ca : Continuous a :=
    ((R.label_cont V.time).comp continuous_subtype_val).subtype_mk _
  refine ⟨fun w => V.put (H (w.1, a w.2)),
    V.cont.comp (cH.comp (continuous_fst.prodMk (ca.comp continuous_snd))),?_,?_,?_,?_⟩
  · intro t y
    change f (V.put (H (t,a y))) = f x
    rw [V.formula,stay,← V.formula,V.put_get x rfl]
  · intro y
    change V.put (H (0,a y)) = y.val
    rw [start]
    exact V.put_get _ (single _ y.property)
  · intro y
    change V.put (H (1,a y)) = x
    rw [finish,V.put_get x rfl]
  · intro t
    change V.put (H (t,⟨R.label V.time x,rfl⟩)) = x
    rw [fixed,V.put_get x rfl]

end Marked
