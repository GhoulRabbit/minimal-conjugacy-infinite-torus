import Marked.Coordinates

open Set MeasureTheory
open scoped unitInterval

namespace Marked.Cube

structure Graph where
  adj : ℕ → ℕ → Prop
  symm : ∀ {i j}, adj i j → adj j i
  noLoops : ∀ i, ¬adj i i

def Graph.comp (g : Graph) : Graph where
  adj i j := i ≠ j ∧ ¬g.adj i j
  symm := fun h => ⟨Ne.symm h.1,fun e => h.2 (g.symm e)⟩
  noLoops := fun _ h => h.1 rfl

def clique (g : Graph) : Set Box :=
  {x | ∀ i j, i ≠ j → x i ≠ ⊥ → x j ≠ ⊥ → g.adj i j}

def Induced (d g : Graph) (b : ℕ → ℕ) : Prop :=
  Function.Injective b ∧ ∀ i j, d.adj i j ↔ g.adj (b i) (b j)

def PreservesGraphs (g d : Graph) (r : Box → Box) : Prop :=
  PreservesLattice r ∧ MapsTo r (clique g) (clique d) ∧
    MapsTo r (clique g.comp) (clique d.comp)

variable {g d : Graph} {b : ℕ → ℕ} {r : Box → Box}

noncomputable def twoSites (i j : ℕ) : Box :=
  fun k => if k = i ∨ k = j then ⊤ else ⊥

lemma two_clique {i j : ℕ} (h : g.adj i j) : twoSites i j ∈ clique g := by
  intro p q ne hp hq
  have mem (k : ℕ) (hk : twoSites i j k ≠ ⊥) : k = i ∨ k = j := by
    by_contra fail
    exact hk (ite_eq_right fail)
  rcases mem p hp with rfl | rfl <;> rcases mem q hq with e | e <;> subst q
  · exact False.elim (ne rfl)
  · exact h
  · exact g.symm h
  · exact False.elim (ne rfl)

lemma from_clique (maps : MapsTo (pull b) (clique g) (clique d))
    {i j : ℕ} (ne : i ≠ j) (h : g.adj (b i) (b j)) : d.adj i j := by
  have e := maps (two_clique h)
  exact e i j ne (by simp [pull,twoSites]) (by simp [pull,twoSites])

theorem induced_iff (bi : Function.Injective b) :
    PreservesGraphs g d (pull b) ↔ Induced d g b := by
  constructor
  · rintro ⟨_,pos,neg⟩
    refine ⟨bi,?_⟩
    intro i j
    by_cases ne : i = j
    · subst j
      simp [g.noLoops,d.noLoops]
    refine ⟨?_,from_clique pos ne⟩
    intro h
    by_contra miss
    have c : (g.comp).adj (b i) (b j) := ⟨bi.ne ne,miss⟩
    exact (from_clique neg ne c).2 h
  · rintro ⟨_,iff_adj⟩
    refine ⟨pull_lattice b,?_,?_⟩
    · intro x hx i j ne pi pj
      exact (iff_adj i j).mpr (hx _ _ (bi.ne ne) pi pj)
    · intro x hx i j ne pi pj
      exact ⟨ne,fun e => (hx _ _ (bi.ne ne) pi pj).2 ((iff_adj i j).mp e)⟩

lemma induced_comp {k : Graph} {c : ℕ → ℕ} (s : Induced d g b) (t : Induced k d c) :
    Induced k g (b ∘ c) :=
  ⟨s.1.comp t.1,fun i j => (t.2 i j).trans (s.2 _ _)⟩

lemma reverse_composition (b c : ℕ → ℕ) : pull c ∘ pull b = pull (b ∘ c) := rfl

theorem recover_graph {m : Measure Box} (u : Uniform m) (mr : MeasurePreserving r m m)
    (cr : Continuous r) (sr : Function.Surjective r) (pres : PreservesGraphs g d r) :
    ∃! b, Induced d g b ∧ r = pull b := by
  obtain ⟨b,⟨bi,rb⟩,_⟩ := coordinate_pullback u mr cr sr pres.1
  exact ⟨b,⟨(induced_iff bi).mp (rb ▸ pres),rb⟩,fun _ p => pull_unique (p.2.symm.trans rb)⟩

theorem same_graph {g d : Graph} (e : clique g = clique d) : g = d := by
  have mf : MapsTo (pull id) (clique g) (clique d) := fun _ h => e ▸ h
  have mb : MapsTo (pull id) (clique d) (clique g) := fun _ h => e.symm ▸ h
  have eq : g.adj = d.adj := by
    funext i j
    apply propext
    by_cases ne : i = j
    · subst j
      simp [g.noLoops,d.noLoops]
    exact ⟨from_clique mf ne,from_clique mb ne⟩
  cases g
  cases d
  simp_all

end Marked.Cube
