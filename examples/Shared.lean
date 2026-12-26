-- This exact file is checked by both luan and the official Lean 4 CLI.
def payout (base multiplier bonus : Nat) : Nat := base * multiplier + bonus

theorem standardRate (base : Nat) : payout base 1 0 = base := by
  exact Nat.mul_one base

theorem bonusOrder (base a b : Nat) :
    payout base 2 (a + b) = payout base 2 (b + a) := by
  rw [Nat.add_comm a b]

theorem consistent (P Q : Prop) (checkRule : P → Q) (h : P) : Q := by
  apply checkRule
  exact h

example : payout 40 2 5 = 85 := by rfl
