import Marked.Structure

open Set Filter Topology MeasureTheory
open scoped unitInterval ENNReal

namespace Marked

variable {V W Q : Type*} [Fintype V] [Fintype W]

/-- Combine the two finite grids on one shell, retaining both copies
of any grid point shared by the two radii. -/
noncomputable def joinWeights (a : Weights V) (b : Weights W) (t : I) :
    Weights (V ⊕ W) where
  w := Sum.elim (fun i => (1-(t : ℝ))*a.w i) (fun i => (t : ℝ)*b.w i)
  nonneg := by
    rintro (i|i)
    · exact mul_nonneg (sub_nonneg.mpr t.property.2) (a.nonneg i)
    · exact mul_nonneg t.property.1 (b.nonneg i)
  total := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum,a.total,b.total,
      mul_one,sub_add_cancel]

variable [MeasurableSpace Q]

theorem join_formula (a : Weights V) (b : Weights W) (g : V → Q) (h : W → Q) (t : I) :
    atomic (Sum.elim g h) (joinWeights a b t) = mix (atomic g a) (atomic h b) t := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [atomic,joinWeights,mix,ProbabilityMeasure.coe_mk,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,Finset.smul_sum,smul_smul,
    ENNReal.ofReal_mul t.property.1, ENNReal.ofReal_mul (sub_nonneg.mpr t.property.2)]
  exact add_comm _ _

variable {D E : Type*} [TopologicalSpace D] [TopologicalSpace E]
    [MetricSpace Q] [BorelSpace Q] {K L : Set (ProbabilityMeasure Q)}
    {P : Chart K D} {U : Chart L E}
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {loc : ∀ j, A j → Q}
    {s : ∀ j, Equiv.Perm (A j)} {r : Q → Q}

def doubleGrid (loc : ∀ j, A j → Q) (j : ℕ) : A j ⊕ A (j+1) → Q :=
  Sum.elim (loc j) (loc (j+1))

def doublePerm (s : ∀ j, Equiv.Perm (A j)) (j : ℕ) : Equiv.Perm (A j ⊕ A (j+1)) :=
  Equiv.sumCongr (s j) (s (j+1))

omit [MeasurableSpace Q] [BorelSpace Q] [∀ j, Fintype (A j)] in
lemma double_approx (h : Approximates loc s r) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Approximates (A := fun n => A (k n) ⊕ A (k n+1)) (fun n => doubleGrid loc (k n))
      (fun n => doublePerm s (k n)) r := by
  intro ε he
  have h' : Tendsto (fun n => k n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (k n)) hk
  filter_upwards [hk.eventually (h ε he),h'.eventually (h ε he)] with n h₁ h₂
  rintro (i|i)
  · exact h₁ i
  · exact h₂ i

def ShellLimit (P : Chart K D) (U : Chart L E) (loc : ∀ j, A j → Q)
    (s : ∀ j, Equiv.Perm (A j)) (x : D) (y : E) : Prop :=
  ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
    ∃ (a : ∀ n, Weights (A (k n) ⊕ A (k n+1))) (u v : ℕ → I),
      Tendsto (fun n => P.q (atomic (doubleGrid loc (k n)) (a n)) (u n) (v n)) atTop (𝓝 x) ∧
      Tendsto (fun n => U.q
        (atomic (fun i => doubleGrid loc (k n) (doublePerm s (k n) i)) (a n))
        (u n) (v n)) atTop (𝓝 y)

variable [CompactSpace Q] [CompactSpace (ProbabilityMeasure Q)]
    [FirstCountableTopology (ProbabilityMeasure Q)] [T2Space D] [T2Space E]

/-- Allows both scalars to oscillate, including at a collapsed interval. -/
theorem shell_formula {f : D → E} {x : D} {y : E} (app : Approximates loc s r)
    (cr : Continuous r) (rule : LabelMap P U cr.measurable f)
    (lim : ShellLimit P U loc s x y) : y = f x := by
  obtain ⟨k,hk,a,u,v,left,right⟩ := lim
  let t := fun n => (atomic (doubleGrid loc (k n)) (a n),u n,v n)
  obtain ⟨⟨μ,i,j⟩,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq t
  have l : x = P.q μ i j :=
    tendsto_nhds_unique (left.comp hφ.tendsto_atTop) ((P.cont.tendsto _).comp ht)
  have hμ : Tendsto (fun j => atomic (doubleGrid loc (k (φ j))) (a (φ j))) atTop (𝓝 μ) :=
    (continuous_fst.tendsto _).comp ht
  have hsc : Tendsto (fun j => (u (φ j),v (φ j))) atTop (𝓝 (i,j)) :=
    (continuous_snd.tendsto _).comp ht
  have hr := transport_limit (a := fun n => a (φ n))
    (double_approx app (hk.comp hφ.tendsto_atTop)) cr hμ
  rw [l,rule]
  exact tendsto_nhds_unique (right.comp hφ.tendsto_atTop)
    ((U.cont.tendsto _).comp (hr.prodMk_nhds hsc))

end Marked
