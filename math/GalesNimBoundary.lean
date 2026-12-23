module

public import GalesNim
public import Mathlib.Data.Nat.Bitwise
public import Batteries.Data.Nat.Bitwise

@[expose] public section

namespace GalesNim

theorem completion_zero_zero {b : Nat} (hb : 0 < b) :
    completion 0 b 0 = 0 ∧ completion 0 0 b = 0 := by
  have hne := Nat.ne_of_gt hb
  constructor
  · exact ((losing_iff_completion (by simp [live, hne])).mp
      (terminal_loses (by simp [active, live, hne]))).symm
  · exact ((losing_iff_completion (by simp [live, hne])).mp
      (terminal_loses (by simp [active, live, hne]))).symm

/-- Three positive Gale heaps reduce to ordinary Nim after subtracting one from each heap.
The ordinary XOR mex step is `Nat.lt_xor_cases` from mathlib. -/
theorem completion_zero_positive (x y : Nat) :
    completion 0 (x + 1) (y + 1) = 1 + (x ^^^ y) := by
  have htwo : 2 ≤ live 0 + live (x + 1) + live (y + 1) := by simp [live]
  apply IsMex.unique (completion_mex htwo)
  constructor
  · intro hex
    rcases hex with ⟨i, hi, _⟩ | ⟨j, hj, he⟩ | ⟨k, hk, he⟩
    · exact (Nat.not_lt_zero i hi).elim
    · cases j with
      | zero => simp [(completion_zero_zero (Nat.succ_pos y)).2] at he
      | succ j =>
        have hsmall : j < x := by omega
        rw [completion_zero_positive j y] at he
        have heq : x ^^^ y = j ^^^ y := by omega
        have hxy : x = j := Nat.xor_left_inj.mp heq
        omega
    · cases k with
      | zero => simp [(completion_zero_zero (Nat.succ_pos x)).1] at he
      | succ k =>
        have hsmall : k < y := by omega
        rw [completion_zero_positive x k] at he
        have heq : x ^^^ y = x ^^^ k := by omega
        have hxy : y = k := Nat.xor_right_inj.mp heq
        omega
  · intro e he
    cases e with
    | zero =>
      exact Or.inr (Or.inl ⟨0, Nat.succ_pos x, (completion_zero_zero (Nat.succ_pos y)).2.symm⟩)
    | succ n =>
      have hn : n < x ^^^ y := by omega
      rcases Nat.lt_xor_cases hn with hleft | hright
      · refine Or.inr (Or.inl ⟨(n ^^^ y) + 1, by omega, ?_⟩)
        rw [completion_zero_positive (n ^^^ y) y]
        simp [Nat.xor_xor_cancel_right, Nat.add_comm]
      · refine Or.inr (Or.inr ⟨(n ^^^ x) + 1, by omega, ?_⟩)
        rw [completion_zero_positive x (n ^^^ x), Nat.xor_comm n x]
        simp [Nat.xor_xor_cancel_left, Nat.add_comm]
termination_by x + y
decreasing_by all_goals omega

private theorem completion_one_zero (c : Nat) : completion 1 0 c = c := by
  have hlive : 0 < live 1 + live 0 + live c := by simp [live]; split <;> omega
  apply ((losing_iff_completion hlive).mp ?_).symm
  apply losing_exchange_ab.mpr
  cases c with
  | zero => exact terminal_loses (by simp [active, live])
  | succ x =>
    apply (losing_iff_completion (by simp [live])).mpr
    simpa [Nat.add_comm] using (completion_zero_positive 0 x).symm

/-- Fixing a heap of size one gives the ordinary two-input XOR section. -/
theorem completion_one (b c : Nat) : completion 1 b c = b ^^^ c :=
  match b, c with
  | 0, c => by simpa using completion_one_zero c
  | x + 1, 0 => by
    simp only [Nat.xor_zero]
    apply ((losing_iff_completion (by simp [live])).mp ?_).symm
    apply losing_exchange_bc.mpr
    exact (losing_iff_completion (by simp [live])).mpr (completion_one_zero (x + 1)).symm
  | x + 1, y + 1 => by
    have htwo : 2 ≤ live 1 + live (x + 1) + live (y + 1) := by simp [live]
    apply IsMex.unique (completion_mex htwo)
    constructor
    · intro hex
      rcases hex with ⟨i, hi, he⟩ | ⟨j, hj, he⟩ | ⟨k, hk, he⟩
      · have hz : i = 0 := by omega
        subst i
        rw [completion_zero_positive x y] at he
        have p := Nat.xor_mod_two_eq (m := x + 1) (n := y + 1)
        have q := Nat.xor_mod_two_eq (m := x) (n := y)
        omega
      · rw [completion_one j (y + 1)] at he
        have eq := Nat.xor_left_inj.mp he
        omega
      · rw [completion_one (x + 1) k] at he
        have eq := Nat.xor_right_inj.mp he
        omega
    · intro e he
      rcases Nat.lt_xor_cases he with hleft | hright
      · refine Or.inr (Or.inl ⟨e ^^^ (y + 1), hleft, ?_⟩)
        rw [completion_one, Nat.xor_xor_cancel_right]
      · refine Or.inr (Or.inr ⟨e ^^^ (x + 1), hright, ?_⟩)
        rw [completion_one, Nat.xor_comm e (x + 1), Nat.xor_xor_cancel_left]
termination_by b + c
decreasing_by all_goals omega

end GalesNim
