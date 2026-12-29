import Marked.Coordinates
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
open scoped unitInterval ENNReal

namespace Marked.Cube

noncomputable def leb : Measure I := Measure.comap Subtype.val (volume : Measure ℝ)

lemma leb_val (s : Set I) : leb s = volume (Subtype.val '' s) :=
  (MeasurableEmbedding.subtypeVal (s := I) measurableSet_Icc).comap_apply _ _

instance probLeb : IsProbabilityMeasure leb := by
  constructor
  rw [leb_val, image_univ, Subtype.range_val]
  change volume (Icc (0 : ℝ) 1) = 1
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

lemma leb_lt (t : I) : leb (Iio t) = ENNReal.ofReal t := by
  have h : Subtype.val '' (Iio t) = Ico 0 (t : ℝ) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property.1,hy⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨x,a,b.le.trans t.property.2⟩,b,rfl⟩
  rw [leb_val,h,Real.volume_Ico,sub_zero]

lemma leb_le (t : I) : leb (Iic t) = ENNReal.ofReal t := by
  have h : Subtype.val '' (Iic t) = Icc 0 (t : ℝ) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property.1,hy⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨x,a,b.trans t.property.2⟩,b,rfl⟩
  rw [leb_val,h,Real.volume_Icc,sub_zero]

/-- Countable product of the restriction of Lebesgue measure to [0,1]. -/
noncomputable def productLaw : ProbabilityMeasure Box :=
  ⟨Measure.infinitePi (fun _ : ℕ => leb),inferInstance⟩

lemma marginal (i : ℕ) {s : Set I} (hs : MeasurableSet s) :
    (productLaw : Measure Box) {x | x i ∈ s} = leb s := by
  let v : ℕ → Set I := fun _ => s
  have e : {x : Box | x i ∈ s} = Set.pi (↑({i} : Finset ℕ)) v := by
    ext x
    simp [v]
  rw [e]
  change Measure.infinitePi (fun _ : ℕ => leb) _ = _
  rw [Measure.infinitePi_pi _ (fun _ _ => hs)]
  simp

lemma uniform_product : Uniform (productLaw : Measure Box) where
  strict i t := (marginal i (measurableSet_Iio (a := t))).trans (leb_lt t)
  weak i t := (marginal i (measurableSet_Iic (a := t))).trans (leb_le t)

instance product_free : NullSingletonClass (productLaw : Measure Box) := by
  constructor
  intro x
  have m := marginal 0 (measurableSet_singleton (x 0))
  rw [leb_val,image_singleton,measure_singleton] at m
  exact measure_mono_null (singleton_subset_iff.mpr (show x 0 ∈ ({x 0} : Set I) by simp)) m

lemma pull_onto {b : ℕ → ℕ} (bi : Function.Injective b) : Function.Surjective (pull b) := by
  intro y
  refine ⟨fun i => y (Function.invFun b i),?_⟩
  funext i
  exact congrArg y (Function.leftInverse_invFun bi i)

/-- Preimages of finite cylinders under an injection-indexed projection
are cylinders on a reindexed finite set, with the same measure. -/
lemma preserves_product {b : ℕ → ℕ} (bi : Function.Injective b) :
    MeasurePreserving (pull b) (productLaw : Measure Box) (productLaw : Measure Box) := by
  have mb := (pull_continuous b).measurable
  refine ⟨mb,?_⟩
  apply Measure.eq_infinitePi (fun _ : ℕ => leb)
  intro s t ht
  let v := fun i => t (Function.invFun b i)
  have hv (j : ℕ) : v (b j) = t j := congrArg t (Function.leftInverse_invFun bi j)
  have ok : ∀ i ∈ s.image b, MeasurableSet (v i) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [hv]
    exact ht _ hj
  have e : pull b ⁻¹' (Set.pi (↑s) t) = Set.pi (↑(s.image b)) v := by
    ext x
    constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      rw [hv]
      exact h _ hj
    · intro h j hj
      change x (b j) ∈ t j
      rw [← hv]
      exact h _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  rw [Measure.map_apply mb (.pi s.countable_toSet ht),e]
  change Measure.infinitePi (fun _ : ℕ => leb) _ = _
  rw [Measure.infinitePi_pi _ ok,Finset.prod_image bi.injOn]
  simp only [hv]

end Marked.Cube
