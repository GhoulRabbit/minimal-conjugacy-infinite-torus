import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas

open Set Topology

namespace Marked

/- A path cannot meet two members of a countable partition into closed sets.
   The only use of completeness is Baire's theorem on the closed remainder. -/
variable {ι : Type*} [Countable ι]

theorem partition_real (F : ι → Set ℝ) (closed : ∀ i, IsClosed (F i))
    (cover : ∀ x, ∃ i, x ∈ F i) (unique : ∀ x i j, x ∈ F i → x ∈ F j → i = j) :
    ∃ i, ∀ x, x ∈ F i := by
  classical
  let R := (⋃ i, interior (F i))ᶜ
  have hR : IsClosed R := (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl
  have hi : ∀ i, IsOpen (F i) := by
    have hnone : ¬R.Nonempty := by
      intro hr
      letI : Nonempty R := hr.to_subtype
      letI : CompleteSpace R := hR.completeSpace_coe
      let A : ι → Set R := fun i => Subtype.val ⁻¹' F i
      have cov : ⋃ i, A i = univ := eq_univ_of_forall fun z => mem_iUnion.mpr (cover z.val)
      obtain ⟨i, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
        (fun i => (closed i).preimage continuous_subtype_val) cov
      have hxF : x.val ∈ F i := show x ∈ A i from interior_subset hx
      obtain ⟨U, op, hu⟩ := isOpen_induced_iff.mp
        (show IsOpen (interior (A i)) from isOpen_interior)
      have hxU : x.val ∈ U := show x ∈ Subtype.val ⁻¹' U from hu.symm ▸ hx
      obtain ⟨l, r, hxI, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds hxU)
      have inside : Ioo l r ⊆ F i := by
        intro y hy
        obtain ⟨j, hj⟩ := cover y
        by_cases eq : j = i
        · exact eq ▸ hj
        have clear : Ioo l r ⊆ (F j)ᶜ ∪ interior (F j) := by
          intro z hz
          by_cases hzj : z ∈ F j
          · right
            refine Classical.byContradiction fun bad => ?_
            have hzR : z ∈ R := by
              intro h
              obtain ⟨k, hk⟩ := mem_iUnion.mp h
              exact bad ((unique z k j (interior_subset hk) hzj) ▸ hk)
            have hzU : (⟨z,hzR⟩ : R) ∈ Subtype.val ⁻¹' U := sub hz
            rw [hu] at hzU
            exact eq (unique z j i hzj (show (⟨z,hzR⟩ : R) ∈ A i from interior_subset hzU))
          · exact Or.inl hzj
        have outside : x.val ∈ (F j)ᶜ := fun h => eq (unique _ _ _ h hxF)
        have allOut : Ioo l r ⊆ (F j)ᶜ :=
          isPreconnected_Ioo.subset_left_of_subset_union (closed j).isOpen_compl
            isOpen_interior (disjoint_left.mpr fun _ ha hb => ha (interior_subset hb))
            clear ⟨x.val,hxI,outside⟩
        exact (allOut hy hj).elim
      exact x.property (mem_iUnion.mpr ⟨i, interior_maximal inside isOpen_Ioo hxI⟩)
    intro i
    suffices F i ⊆ interior (F i) from isOpen_iff_mem_nhds.mpr fun x hx =>
      mem_interior_iff_mem_nhds.mp (this hx)
    intro x hx
    have hxU : x ∈ ⋃ j, interior (F j) := by
      refine Classical.byContradiction fun bad => ?_
      exact hnone ⟨x,bad⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxU
    exact (unique x j i (interior_subset hj) hx) ▸ hj
  obtain ⟨i, hi0⟩ := cover 0
  exact ⟨i, fun x => (show F i = univ from
    (IsClopen.eq_univ ⟨closed i, hi i⟩ ⟨0,hi0⟩)).symm ▸ mem_univ x⟩

theorem partition_constant {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (F : ι → Set X) (closed : ∀ i, IsClosed (F i)) (cover : ∀ x, ∃ i, x ∈ F i)
    (unique : ∀ x i j, x ∈ F i → x ∈ F j → i = j) : ∃ i, ∀ x, x ∈ F i := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i, hi⟩ := cover x
  refine ⟨i, fun y => ?_⟩
  let γ := (PathConnectedSpace.joined x y).somePath
  obtain ⟨j, hj⟩ := partition_real (fun j => γ.extend ⁻¹' F j)
    (fun j => (closed j).preimage γ.continuous_extend) (fun t => cover (γ.extend t))
    (fun t => unique (γ.extend t))
  have hx : γ.extend 0 ∈ F j := hj 0
  have hy : γ.extend 1 ∈ F j := hj 1
  rw [γ.extend_zero] at hx
  rw [γ.extend_one] at hy
  exact (unique x j i hx hi) ▸ hy

end Marked
