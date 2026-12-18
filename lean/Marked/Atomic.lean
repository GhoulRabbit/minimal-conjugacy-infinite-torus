import Marked.Quadrature

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Marked

variable {W Q : Type*} [Fintype W] [MeasurableSpace Q]

/-- The actual atomic probability, allowing repetitions in the list of locations. -/
noncomputable def atomic (g : W → Q) (a : Weights W) : ProbabilityMeasure Q :=
  ⟨∑ i, ENNReal.ofReal (a.w i) • Measure.dirac (g i), by
    constructor
    rw [Measure.finset_sum_apply]
    simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => a.nonneg i),a.total,ENNReal.ofReal_one]⟩

noncomputable def oneWeight (i : W) : Weights W := by
  classical
  exact ⟨fun k => if k = i then 1 else 0, fun k => by by_cases h : k = i <;> simp [h], by simp⟩

theorem one_atomic (g : W → Q) (i : W) : atomic g (oneWeight i) = pointMass (g i) := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  change ∑ k, ENNReal.ofReal ((oneWeight i).w k) • Measure.dirac (g k) = Measure.dirac (g i)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [oneWeight]
  · intro k _ h
    simp [oneWeight,h]

variable [MetricSpace Q] [BorelSpace Q]

theorem atomic_test (g : W → Q) (a : Weights W) (f : BoundedContinuousFunction Q ℝ) :
    (∫ x, f x ∂(atomic g a : Measure Q)) = ∑ i, a.w i * f (g i) := by
  let m := fun i => ENNReal.ofReal (a.w i) • Measure.dirac (g i)
  have hi : ∀ i ∈ Finset.univ, Integrable f (m i) :=
    fun i _ => (f.integrable _).smul_measure ENNReal.ofReal_ne_top
  change (∫ x, f x ∂∑ i, m i) = _
  rw [integral_finset_sum_measure hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold m
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (a.nonneg i),smul_eq_mul]

variable {A : ℕ → Type*} [∀ j, Fintype (A j)] {g : ∀ j, A j → Q}
    {a : ∀ j, Weights (A j)} {μ : ProbabilityMeasure Q}

theorem atomic_convergence :
    Tendsto (fun j => atomic (g j) (a j)) atTop (𝓝 μ) ↔ Samples g a μ := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  simp only [atomic_test,Samples]

variable [CompactSpace Q]

theorem transport_limit {s : ∀ j, Equiv.Perm (A j)} {r : Q → Q}
    (h : Approximates g s r) (hc : Continuous r)
    (lim : Tendsto (fun j => atomic (g j) (a j)) atTop (𝓝 μ)) :
    Tendsto (fun j => atomic (fun i => g j (s j i)) (a j))
      atTop (𝓝 (push hc.measurable μ)) :=
  atomic_convergence.mpr (grid_transport h hc (atomic_convergence.mp lim))

theorem atomic_approximation {base : Measure Q} {P : ∀ j, Cells base (A j)}
    (mesh : SmallCells P g) (μ : ProbabilityMeasure Q) :
    Tendsto (fun j => atomic (g j) (cellWeights (P j) μ)) atTop (𝓝 μ) :=
  atomic_convergence.mpr (cell_samples mesh μ)

end Marked
