import Marked.Mixtures
import Mathlib.Tactic.FinCases

open Set MeasureTheory
open scoped ENNReal

namespace Marked.Tag

abbrev Triple (Q : Type*) := Q × Q × Q
abbrev Record (Q : Type*) := Fin 4 × Triple Q

variable {Q : Type*} [MeasurableSpace Q] {r : Q → Q}

def act (r : Q → Q) (a : Record Q) : Record Q :=
  (a.1,r a.2.1,r a.2.2.1,r a.2.2.2)

noncomputable def atoms (t : Triple Q) : Measure Q :=
  Measure.dirac t.1 + (2 : ℝ≥0∞) • Measure.dirac t.2.1 + (4 : ℝ≥0∞) • Measure.dirac t.2.2

noncomputable def code (μ : ProbabilityMeasure Q) (a : Record Q) : Measure Q :=
  ((7 * (3 - a.1.val + 1) : ℕ) : ℝ≥0∞) • (μ : Measure Q) +
  ((a.1.val + 1 : ℕ) : ℝ≥0∞) • atoms a.2

lemma total (μ : ProbabilityMeasure Q) (a : Record Q) : code μ a univ = 35 := by
  obtain ⟨i,t⟩ := a
  fin_cases i <;> norm_num [code,atoms,add_apply,smul_apply,smul_eq_mul]

noncomputable def tag (μ : ProbabilityMeasure Q) (a : Record Q) : ProbabilityMeasure Q :=
  ⟨(35 : ℝ≥0∞)⁻¹ • code μ a, by
    constructor
    rw [smul_apply,smul_eq_mul,total]
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)⟩

lemma push_tag {μ : ProbabilityMeasure Q}
    (h : MeasurePreserving r (μ : Measure Q) (μ : Measure Q)) (a : Record Q) :
    push h.measurable (tag μ a) = tag μ (act r a) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map r ((35 : ℝ≥0∞)⁻¹ • code μ a) = (35 : ℝ≥0∞)⁻¹ • code μ (act r a)
  have hs (c : ℝ≥0∞) (ρ : Measure Q) := Measure.map_smul c (μ := ρ) h.measurable.aemeasurable
  simp only [code,atoms,act,hs,Measure.map_add _ _ h.measurable,
    Measure.map_dirac' h.measurable,h.map_eq]

lemma code_eq {μ : ProbabilityMeasure Q} {a b : Record Q} (e : tag μ a = tag μ b) :
    code μ a = code μ b := by
  have h := congrArg (fun ν : ProbabilityMeasure Q => (ν : Measure Q)) e
  change (35 : ℝ≥0∞)⁻¹ • code μ a = (35 : ℝ≥0∞)⁻¹ • code μ b at h
  have k := congrArg (fun ν : Measure Q => (35 : ℝ≥0∞) • ν) h
  simp only [smul_smul, ENNReal.mul_inv_cancel (by norm_num : (35 : ℝ≥0∞) ≠ 0)
    (by finiteness),one_smul] at k
  exact k

lemma finite_mass (μ : ProbabilityMeasure Q) [NullSingletonClass (μ : Measure Q)]
    (a : Record Q) {s : Set Q} (fs : s.Finite) (x : a.2.1 ∈ s)
    (y : a.2.2.1 ∈ s) (z : a.2.2.2 ∈ s) :
    code μ a s = ((a.1.val + 1 : ℕ) : ℝ≥0∞) * 7 := by
  norm_num [code,atoms,add_apply,smul_apply,smul_eq_mul,
    fs.measure_zero,Measure.dirac_apply_of_mem x,Measure.dirac_apply_of_mem y,
    Measure.dirac_apply_of_mem z]
  ring

lemma which {μ : ProbabilityMeasure Q} [NullSingletonClass (μ : Measure Q)]
    {a b : Record Q} (e : code μ a = code μ b) : a.1 = b.1 := by
  let s : Set Q := {a.2.1,a.2.2.1,a.2.2.2,b.2.1,b.2.2.1,b.2.2.2}
  have fs : s.Finite := by
    unfold s
    repeat' apply Set.Finite.insert
    exact finite_singleton _
  have h := congrArg (fun ν : Measure Q => ν s) e
  change code μ a s = code μ b s at h
  rw [finite_mass μ a fs (by simp [s]) (by simp [s]) (by simp [s]),
      finite_mass μ b fs (by simp [s]) (by simp [s]) (by simp [s])] at h
  have e' := (ENNReal.mul_left_inj (by norm_num : (7 : ℝ≥0∞) ≠ 0)
    (by finiteness)).mp h
  exact Fin.ext (Nat.add_right_cancel (Nat.cast_inj.mp e'))

lemma singleton_eq {μ : ProbabilityMeasure Q} [NullSingletonClass (μ : Measure Q)]
    {i : Fin 4} {a b : Triple Q} (e : code μ (i,a) = code μ (i,b)) (x : Q) :
    atoms a {x} = atoms b {x} := by
  have h := congrArg (fun ν : Measure Q => ν {x}) e
  change code μ (i,a) {x} = code μ (i,b) {x} at h
  simp only [code, add_apply, smul_apply, smul_eq_mul, measure_singleton,
    mul_zero, zero_add] at h
  exact (ENNReal.mul_right_inj (by exact_mod_cast Nat.succ_ne_zero i.val :
    ((i.val + 1 : ℕ) : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top _)).mp h

open Classical in
noncomputable def binary (a : Triple Q) (x : Q) : ℕ :=
  (if a.1 = x then 1 else 0) + (if a.2.1 = x then 2 else 0) +
    (if a.2.2 = x then 4 else 0)

lemma digits [MeasurableSingletonClass Q] (a : Triple Q) (x : Q) :
    atoms a {x} = (binary a x : ℝ≥0∞) := by
  classical
  simp only [atoms, add_apply, smul_apply,smul_eq_mul, binary,
    Measure.dirac_apply' _ (measurableSet_singleton x),indicator,mem_singleton_iff,
    Pi.one_apply,Nat.cast_add,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
  simp [mul_ite]

omit [MeasurableSpace Q] in
lemma decoder {a b : Triple Q} (h : ∀ x, binary a x = binary b x) : a = b := by
  classical
  have he (x : Q) : (a.1 = x ↔ b.1 = x) ∧ (a.2.1 = x ↔ b.2.1 = x) ∧
      (a.2.2 = x ↔ b.2.2 = x) := by
    have e := h x
    unfold binary at e
    split_ifs at e <;> first | contradiction | (norm_num at e; done) | tauto
  exact Prod.ext ((he _).1.mpr rfl)
    (Prod.ext ((he _).2.1.mpr rfl) ((he _).2.2.mpr rfl))

theorem recover [MeasurableSingletonClass Q] (μ : ProbabilityMeasure Q)
    [NullSingletonClass (μ : Measure Q)] : Function.Injective (tag μ) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have e := code_eq he
  have h : i = j := which e
  subst j
  apply congrArg (fun w => (i,w))
  apply decoder
  intro x
  have d := singleton_eq e x
  rw [digits,digits] at d
  exact Nat.cast_inj.mp d

end Marked.Tag
