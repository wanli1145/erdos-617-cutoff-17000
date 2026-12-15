module
public import Bound
public import New617.Template

public section
namespace Balanced17000

/-- Formal Conjectures #617, restricted to r ≥ 17000. Values on loops are irrelevant. -/
theorem erdos_617_ge_17000 :
    ∀ r : ℕ, 17000 ≤ r →
      ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = r ^ 2 + 1 →
        ∀ (coloring : Sym2 V → Fin r), ∃ (S : Finset V) (k : Fin r),
          S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring (Sym2.mk u v) ≠ k := by
  intro r hr V _ _ size coloring
  obtain ⟨S,k,hS,avoid⟩ := missing hr size (fun e => coloring e.val)
  exact ⟨S,k,hS,fun x hx y hy h => avoid x hx y hy h⟩

theorem initial_goal :
    ∀ r : ℕ, 99999 ≤ r →
      ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = r ^ 2 + 1 →
        ∀ (coloring : Sym2 V → Fin r), ∃ (S : Finset V) (k : Fin r),
          S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring (Sym2.mk u v) ≠ k :=
  fun r hr => erdos_617_ge_17000 r (le_trans (by decide) hr)
end Balanced17000

#check @Balanced17000.erdos_617_ge_17000
#check @Balanced17000.missing
#check @Balanced17000.colors
#check @Balanced17000.cutoff
#print axioms Balanced17000.erdos_617_ge_17000
#print axioms Balanced17000.initial_goal
#print axioms Balanced17000.missing
#print axioms Balanced17000.colors
#print axioms Balanced17000.cutoff

#check @PairTemplate.greatest_for_cutoff
#print axioms PairTemplate.greatest_for_cutoff
#print axioms CaseA.Model.Frame.deficitLoads
#print axioms CaseA.Model.Frame.State.single
#print axioms CaseA.Model.Frame.State.pairCredit
#print axioms CaseA.Model.rowTouch
#print axioms CaseA.Model.Frame.State.giRows
#print axioms CaseA.seed_exists
#print axioms CaseA.Model.deficit_strong
