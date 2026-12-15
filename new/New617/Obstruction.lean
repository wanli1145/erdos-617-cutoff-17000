module
public import New617.Deficit
@[expose] public section

namespace PairTemplate

/-- The published integer tests, with the pair credit P and rounding allowance S free. -/
def Tests (P S l u w a k : ℕ) : Prop :=
  l ≤ P ∧ u ≤ a ∧ u+w+2 ≤ 10000 ∧
  u*(P-l)+S ≤ w*w ∧
  (2*(w+1)+a)*(a+1) < 2*9999*(a-u) ∧
  (10000+w+k)*(u+k+1) < 2*9999*k ∧
  3*w+3*a+k+4 ≤ 10000

/-- Each unit interval lies inside at least one valid band. -/
def Covers (P S : ℕ) : Prop :=
  ∀ i : ℕ, 1111 ≤ i → i < P →
    ∃ l u w a k : ℕ, l ≤ i ∧ i+1 ≤ u ∧ Tests P S l u w a k

/-- The two payment inequalities and their joint cost force w ≤ 361
as soon as the upper endpoint reaches 1554. -/
theorem cap {P S l u w a k : ℕ} (test : Tests P S l u w a k) (hi : 1554 ≤ u) :
    w ≤ 361 := by
  obtain ⟨_,ua,_,_,first,second,total⟩ := test
  by_contra! big
  have ha : 1777 ≤ a := by
    by_contra! small
    have m := Nat.mul_le_mul_right (a+1) (show 726+a ≤ 2*(w+1)+a by omega)
    have f : (726+a)*(a+1)+19998*1554 < 19998*a := by omega
    have z : (726+(a:ℤ))*((a:ℤ)+1)+19998*1554 < 19998*(a:ℤ) := by exact_mod_cast f
    have gap : 0 ≤ ((1776:ℤ)-a)*((17495:ℤ)-a) := mul_nonneg (by omega) (by omega)
    linarith only [z,gap]
  have hk : 3580 ≤ k := by
    by_contra! small
    have m := Nat.mul_le_mul (show 10362+k ≤ 10000+w+k by omega)
      (show 1555+k ≤ u+k+1 by omega)
    have f : (10362+k)*(1555+k) < 19998*k := by omega
    have z : (10362+(k:ℤ))*(1555+(k:ℤ)) < 19998*(k:ℤ) := by exact_mod_cast f
    have gap : 0 ≤ ((3579:ℤ)-k)*((4502:ℤ)-k) := mul_nonneg (by omega) (by omega)
    linarith only [z,gap]
  omega

/-- A necessary condition for the integer template, not an obstruction to other proofs. -/
theorem obstruction {P S : ℕ} (cover : Covers P S) :
    P ≤ 1553 + (130321-S)/1554 := by
  by_cases h : 1553 < P
  · obtain ⟨l,u,w,a,k,lo,hi,t⟩ := cover 1553 (by decide) h
    have b := cap t hi
    have sq := t.2.2.2.1
    have low := Nat.mul_le_mul hi (show P-1553 ≤ P-l by omega)
    have high := Nat.mul_le_mul b b
    change 1554*(P-1553) ≤ u*(P-l) at low
    omega
  omega

#print axioms obstruction
end PairTemplate
