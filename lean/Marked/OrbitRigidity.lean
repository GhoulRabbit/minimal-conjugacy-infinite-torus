import Marked.Section

open Set Filter Topology

namespace Marked

variable {X Y Z D E G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace D] [TopologicalSpace E]
    {S : System X} {T : System Y} {A : System Z} {p q : ℤ} {f : X → Y}
    {R : Recording S Z D} {U : Recording T Z E} {B : Frame A G}

def Lone (U : Recording T Z E) (y : Y) : Prop := ∀ z, U.base z = U.base y → z = y

theorem lone_along {y : Y} (hy : Lone U y) (j : ℤ) : Lone U (T.act j y) := by
  intro z hz
  apply shift_injective T (-j)
  have t := U.stable z _ hz (-j)
  rw [inverse_times] at t ⊢
  exact hy _ t

theorem above_tracks (s : Extension R B) (t : Extension U B)
    {d : ℤ} {g : G} (ab : Above R U B f d g) (n : ℤ) (x : X) :
    U.base (f (S.act n x)) = U.base (T.act n (f x)) := by
  rw [ab, s.eqv, B.eqv, t.eqv, ab, commute_times A d]

/-- One regular point and the dense orbit of a preimage suffice to descend
from commutation with an equal nonzero power to commutation at every time. -/
theorem full_time [T2Space Y] (s : Extension R B) (t : Extension U B)
    (mins : TotalMinimal S) (hp : p ≠ 0) (hf : Continuous f) (h : Tracks S p T p f)
    {d : ℤ} {g : G} (ab : Above R U B f d g)
    {x : X} (hx : Lone U (f x)) (i : ℤ) (z : X) :
    f (S.act i z) = T.act i (f z) := by
  have he : f ∘ S.act i = T.act i ∘ f := by
    apply (mins p hp x).equalizer (hf.comp (S.cont i)) ((T.cont i).comp hf)
    funext n
    have l : Lone U (f (S.act (p*n) x)) := by rw [h x n]; exact lone_along hx _
    exact lone_along l i _ (above_tracks s t ab _ _)
  exact congrFun he z

/-- The classification of time multipliers for continuous orbit maps.
Both "minimal" hypotheses concern all nonzero powers. The tower and section
hypotheses are the geometric inputs established in the manuscript. -/
theorem orbit_rigidity [PathConnectedSpace X] [CompactSpace X] [FirstCountableTopology X]
    [T2Space Y] [T2Space Z] [T2Space D] [T2Space E]
    (s : Extension R B) (t : Extension U B) (mins : TotalMinimal S) (mint : TotalMinimal T)
    (free : Free T) (split : ∃ a b, U.base a = U.base b ∧ a ≠ b) (thin : ∃ y, Lone U y)
    (hp : p ≠ 0) (hq : q ≠ 0) (hf : Continuous f) (h : OrbitMap S p T q f)
    (ne : ∃ x y, f x ≠ f y) :
    q ∣ p ∧ Function.Surjective f ∧ (∃ d g, Above R U B f d g) ∧
      ∀ i x, f (S.act i x) = T.act i (f x) := by
  obtain ⟨n,hn⟩ := orbit_time hq free hf h
  obtain ⟨a,b,diff⟩ := ne
  have hq' := genuine_time mins hp hf hn diff
  have onto := hits_everywhere mint hq' hf hn
  obtain ⟨he,d,g,ab⟩ := base_rigidity s t mins mint hp hq' hf hn split
  obtain ⟨y,hy⟩ := thin
  obtain ⟨x,rfl⟩ := onto y
  exact ⟨⟨n,he⟩,onto,⟨d,g,ab⟩,full_time s t mins hp hf (he.symm ▸ hn) ab hy⟩

theorem orbit_of_divisor (c : ∀ i x, f (S.act i x) = T.act i (f x))
    (hd : q ∣ p) : OrbitMap S p T q f := by
  obtain ⟨n,rfl⟩ := hd
  intro x k
  exact ⟨n*k, by rw [c,mul_assoc]⟩

/-- If the image of just one orbit contains the first target step, equality
of absolute exponents follows from the divisibility already obtained. -/
theorem onto_time (c : ∀ i x, f (S.act i x) = T.act i (f x)) (free : Free T)
    (hd : q ∣ p) {x : X} {m : ℤ} (hit : f (S.act (p*m) x) = T.act q (f x)) :
    p = q ∨ p = -q := by
  rw [c] at hit
  have e : p*m = q := free (f x) hit
  exact abs_eq_abs.mp (le_antisymm
    (by
      by_cases hq : q = 0
      · have : p = 0 := hq ▸ (show q ∣ p from hd) |> zero_dvd_iff.mp
        simp [this]
      exact Int.le_of_dvd (abs_pos.mpr hq) (by rw [abs_dvd, dvd_abs]; exact ⟨m,e.symm⟩))
    (by
      by_cases hp : p = 0
      · rw [← e,hp,zero_mul]
      exact Int.le_of_dvd (abs_pos.mpr hp) (by rwa [abs_dvd,dvd_abs])))

end Marked
