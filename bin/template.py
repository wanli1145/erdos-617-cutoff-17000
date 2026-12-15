"""Write the four constructive template witnesses. The Lean kernel checks each inequality."""
import json
from pathlib import Path
root=Path(__file__).resolve().parents[1]
src="""module
public import New617.Obstruction
@[expose] public section
namespace PairTemplate

/-- A suffix of a discrete cover. -/
def From (P S n : ℕ) : Prop :=
  ∀ i : ℕ, n ≤ i → i < P → ∃ l u w a k : ℕ, l ≤ i ∧ i+1 ≤ u ∧ Tests P S l u w a k

private lemma step {P S l : ℕ} (u w a k : ℕ) (test : Tests P S l u w a k)
    (tail : From P S u) : From P S l := by
  intro i lo hi
  by_cases h : i < u
  · exact ⟨l,u,w,a,k,lo,h,test⟩
  exact tail i (by omega) hi

private lemma monotone {P S s : ℕ} (t : Covers P S) (h : s ≤ S) : Covers P s := by
  intro i lo hi
  obtain ⟨l,u,w,a,k,ll,uu,r,b,c,d,e,f,g⟩ := t i lo hi
  exact ⟨l,u,w,a,k,ll,uu,r,b,c,(Nat.add_le_add_left h _).trans d,e,f,g⟩
"""
for item in json.loads((root/'cert/extrema.json').read_text()):
    P,S=item['P'],item['slack']
    src+=f"""
set_option maxHeartbeats 5000000 in
private lemma attain{P} : Covers {P} {S} := by
  change From {P} {S} 1111
"""
    for t in item['bands']:
        src+="  refine step {u} {w} {a} {k} (by unfold Tests; decide) ?_\n".format(**t)
    src+="  intro i lo hi\n  omega\n"
src+="""
/-- Optimality for the published integer inequalities alone. -/
theorem greatest (S : ℕ) (lo : 5001 ≤ S) (hi : S ≤ 10001) :
    IsGreatest {P : ℕ | Covers P S} (1553+(130321-S)/1554) := by
  refine ⟨?_, fun _ h => obstruction h⟩
  change Covers _ S
  by_cases a : S ≤ 6001
  · rw [show 1553+(130321-S)/1554 = 1633 by omega]
    exact monotone attain1633 a
  by_cases b : S ≤ 7555
  · rw [show 1553+(130321-S)/1554 = 1632 by omega]
    exact monotone attain1632 b
  by_cases c : S ≤ 9109
  · rw [show 1553+(130321-S)/1554 = 1631 by omega]
    exact monotone attain1631 c
  rw [show 1553+(130321-S)/1554 = 1630 by omega]
  exact monotone attain1630 hi

theorem greatest_for_cutoff (R : ℕ) (lo : 10000 ≤ R) (hi : R ≤ 20000) :
    IsGreatest {P : ℕ | Covers P (100000000/R+1)} (1553+(130321-(100000000/R+1))/1554) := by
  have p : 0 < R := by omega
  have b : 5000 ≤ 100000000/R := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have t : 100000000/R < 10001 := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
  exact greatest _ (by omega) (by omega)

#print axioms greatest_for_cutoff
end PairTemplate
"""
f=root/'lean/New617/Template.lean'
if not f.exists() or f.read_text()!=src:f.write_text(src)
