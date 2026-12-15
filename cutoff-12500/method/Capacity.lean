import Mathlib.Tactic

theorem sharp_capacity : ∀ (g t b C B : ℕ) (a A : ℕ → ℕ), t ≤ C → max g (2*t) + b + t ≤ B → ((∀ u v s w : ℕ, t ≤ v → v ≤ u → g ≤ u+v → b ≤ s → t ≤ w → w ≤ C → u+v+s+w ≤ B → ∃ i, t ≤ a i ∧ w ≤ A i) ↔ ∃ i, t ≤ a i ∧ min C (B - (max g (2*t) + b)) ≤ A i) := by
  intro g t b C B a A small room
  constructor
  · intro h
    exact h (max g (2*t) - t) t b (min C (B - (max g (2*t) + b)))
      le_rfl (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
  · rintro ⟨i,hi,cap⟩ u v s w tv vu pair mid lo size budget
    exact ⟨i,hi,le_trans (by omega) cap⟩

#print axioms sharp_capacity
