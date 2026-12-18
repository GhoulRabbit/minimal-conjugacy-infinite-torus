import Marked.Atomic
import Marked.Extract

open Set Filter Topology MeasureTheory
open scoped unitInterval

namespace Marked

variable {Q D E : Type*} [MetricSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [TopologicalSpace D] [TopologicalSpace E] {K L : Set (ProbabilityMeasure Q)}
    {P : Chart K D} {U : Chart L E} {J : D → E} {r : Q → Q}
    {A : ℕ → Type*} [∀ j, Fintype (A j)] {g : ∀ j, A j → Q}
    {s : ∀ j, Equiv.Perm (A j)}

/-- Equation for arbitrary selections at exact radii. Fixed scalar coordinates
suffice here. Input probabilities and their permuted images are genuine measures. -/
def Reads (P : Chart K D) (U : Chart L E) (J : D → E) (g : ∀ j, A j → Q)
    (s : ∀ j, Equiv.Perm (A j)) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a : ∀ n, Weights (A (φ n)), ∀ μ,
    Tendsto (fun n => atomic (g (φ n)) (a n)) atTop (𝓝 μ) →
    ∀ u v, Tendsto
      (fun n => U.q (atomic (fun i => g (φ n) (s (φ n) i)) (a n)) u v)
      atTop (𝓝 (J (P.q μ u v)))

theorem fixed_scalars (U : Chart L E) (u v : I) :
    Continuous (fun μ => U.q μ u v) :=
  U.cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))

theorem map_continuous [CompactSpace (ProbabilityMeasure Q)] [T2Space D]
    (rc : Continuous r) (h : LabelMap P U rc.measurable J) : Continuous J := by
  let q := fun w : ProbabilityMeasure Q × I × I => P.q w.1 w.2.1 w.2.2
  have full : Function.Surjective q := by
    intro z
    obtain ⟨μ,u,v,hz⟩ := P.full z
    exact ⟨(μ,u,v),hz⟩
  have quotient : IsQuotientMap q := P.cont.isClosedMap.isQuotientMap P.cont full
  rw [quotient.continuous_iff]
  have pe : Continuous (push rc.measurable) := ProbabilityMeasure.continuous_map rc
  have eq : J ∘ q = (fun w : ProbabilityMeasure Q × I × I =>
      U.q (push rc.measurable w.1) w.2.1 w.2.2) := funext fun w => h _ _ _
  rw [eq]
  exact U.cont.comp ((pe.comp continuous_fst).prodMk continuous_snd)

omit [MeasurableSpace Q] [BorelSpace Q] [∀ j, Fintype (A j)] in
theorem grid_subsequence (h : Approximates g s r) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Approximates (A := fun n => A (φ n)) (fun n => g (φ n)) (fun n => s (φ n)) r := by
  intro ε he
  exact hφ.tendsto_atTop.eventually (h _ he)

variable [CompactSpace Q]

theorem reads_of_limit (h : Approximates g s r) (rc : Continuous r)
    (hm : LabelMap P U rc.measurable J) : Reads P U J g s := by
  intro φ hφ a μ lim u v
  rw [hm _ _ _]
  exact ((fixed_scalars U u v).tendsto _).comp
    (transport_limit (a := a) (grid_subsequence h hφ) rc lim)

variable [T2Space E] {base : Measure Q} {C : ∀ j, Cells base (A j)}

theorem label_of_limit (mesh : SmallCells C g) (read : Reads P U J g s)
    (h : Approximates g s r) (rc : Continuous r) : LabelMap P U rc.measurable J := by
  intro μ u v
  have lim := atomic_approximation mesh μ
  have l₁ := read id strictMono_id (fun j => cellWeights (C j) μ) μ lim u v
  have l₂ := ((fixed_scalars U u v).tendsto _).comp (transport_limit h rc lim)
  exact tendsto_nhds_unique l₁ l₂

/-- Recover the limiting map from point masses and then the entire fiber formula. -/
theorem limit_of_reads (mesh : SmallCells C g) (hc : Continuous J)
    (read : Reads P U J g s) :
    ∃ r : Q → Q, ∃ rc : Continuous r, Approximates g s r ∧
      LabelMap P U rc.measurable J ∧ MapsTo (push rc.measurable) K L := by
  have test : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ i : ∀ n, A (φ n), ∀ x,
      Tendsto (fun n => g (φ n) (i n)) atTop (𝓝 x) →
      Tendsto (fun n => U.q (pointMass (g (φ n) (s (φ n) (i n)))) 1 0)
        atTop (𝓝 (J (P.q (pointMass x) 1 0))) := by
    intro φ hφ i x hi
    have hx : Tendsto (fun n => atomic (g (φ n)) (oneWeight (i n))) atTop
        (𝓝 (pointMass x)) := by
      simp only [one_atomic]
      exact (point_cont.tendsto _).comp hi
    simpa only [one_atomic] using read φ hφ (fun n => oneWeight (i n)) _ hx 1 0
  obtain ⟨r,rc,h,_⟩ := read_points P U hc (cells_dense mesh) 1 0 test
  have hm := label_of_limit mesh read h rc
  exact ⟨r,rc,h,hm,maps_marks hm⟩

theorem read_iff [CompactSpace (ProbabilityMeasure Q)] [T2Space D] (mesh : SmallCells C g)
    (P : Chart K D) (U : Chart L E) (s : ∀ j, Equiv.Perm (A j)) :
    (∃ J, Continuous J ∧ Reads P U J g s) ↔
      ∃ r : Q → Q, ∃ rc : Continuous r, Approximates g s r ∧ MapsTo (push rc.measurable) K L := by
  constructor
  · rintro ⟨J,hc,read⟩
    obtain ⟨r,rc,h,_,hm⟩ := limit_of_reads mesh hc read
    exact ⟨r,rc,h,hm⟩
  · rintro ⟨r,rc,h,hm⟩
    obtain ⟨J,hJ⟩ := chart_lift P U rc.measurable hm
    exact ⟨J,map_continuous rc hJ,reads_of_limit h rc hJ⟩

end Marked
