module

public import GalesNimConvergence

@[expose] public section

namespace GalesNim

open SymmetricMexWindow

theorem section_fixed_one {a b : Nat} (ha : 0 < a) :
    completion a b 1 = 1 ↔ b = a ^^^ 1 := by
  have original : Losing ⟨a, b, 1, 1⟩ ↔ 1 = completion a b 1 := by
    apply losing_iff_completion
    simp [live, Nat.ne_of_gt ha]
  have other : Losing ⟨1, 1, a, b⟩ ↔ b = (a ^^^ 1) := by
    rw [← Nat.xor_comm, ← completion_one 1 a]
    exact losing_iff_completion (by simp [live, Nat.ne_of_gt ha])
  constructor
  · intro h
    exact other.mp (losing_exchange_pairs.mp (original.mpr h.symm))
  · intro h
    exact (original.mp (losing_exchange_pairs.mpr (other.mpr h))).symm

theorem section_no_fixed_zero {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    completion a b 0 ≠ 0 := by
  intro h
  have emptyPair : Losing ⟨a, 0, 0, 0⟩ := terminal_loses (by simp [active, live, Nat.ne_of_gt ha])
  have cmp : 0 = completion a 0 0 :=
    (losing_iff_completion (by simp [live, Nat.ne_of_gt ha])).mp emptyPair
  have rule := (section_mex_row ha hb) 0
  apply rule.1
  exact Or.inl (Or.inr ⟨0, hb, h.trans cmp⟩)

theorem section_window_parity_step {a b : Nat} (ha : 0 < a) (hb : 0 < b) (c : Nat) :
    windowParity (rowWindow (a + b) (completion a b) (c + 1)) =
      windowParity (rowWindow (a + b) (completion a b) c) +
        (if completion a b c = c then 0 else 1) := by
  classical
  let row := completion a b
  let phase := phaseAt (a + b) (sectionForbidden a b) c
  let w := a + b - 1
  have hw : w + 1 = a + b := by dsimp [w]; omega
  have old : rowWindow (a + b) row c =
      decide (row c < c) :: (List.ofFn fun j : Fin w => decide (row (c + (j.val + 1)) < c)) := by
    rw [← hw]
    simp [rowWindow, List.ofFn_succ]
  have inverse := section_involutive (a := a) (b := b) (by simp [live, Nat.ne_of_gt ha, Nat.ne_of_gt hb])
  have self : (phase.selfAllowed = true ∧ decide (row c < c) = false) ↔ row c = c := by
    simpa [phase, phaseAt] using (mexRow_self_iff (section_mex_row ha hb) inverse c).symm
  rw [← section_window_step ha hb c]
  change windowParity (step phase (rowWindow (a + b) row c)) =
    windowParity (rowWindow (a + b) row c) + (if row c = c then 0 else 1)
  rw [old, step_parity_of_head]
  simp only [self]

/-- Off-diagonal windows have the parity of the number of preceding vertices,
corrected by the only possible self-pair at 1. -/
theorem section_window_parity {a b c : Nat} (ha : 0 < a) (hab : a < b) (hc : 2 ≤ c) :
    windowParity (rowWindow (a + b) (completion a b) c) =
      (c : ZMod 2) + (if b = a ^^^ 1 then 1 else 0) := by
  let row := completion a b
  let parity (n : Nat) := windowParity (rowWindow (a + b) row n)
  have hb : 0 < b := by omega
  have zero : parity 0 = 0 := by
    simp [parity, rowWindow, windowParity, List.ofFn_const, List.count_replicate]
  have one : parity 1 = 1 := by
    simpa only [parity, row, Nat.zero_add, zero_add, zero, if_neg (section_no_fixed_zero ha hb)] using
      section_window_parity_step ha hb 0
  have firstTwo : parity 2 = (2 : ZMod 2) + (if b = a ^^^ 1 then 1 else 0) := by
    have event := section_window_parity_step ha hb 1
    change parity 2 = parity 1 + (if row 1 = 1 then 0 else 1) at event
    rw [event, one]
    change (1 : ZMod 2) + (if completion a b 1 = 1 then 0 else 1) = _
    simp only [section_fixed_one ha]
    by_cases h : b = a ^^^ 1 <;> simp [h] <;> decide
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hc
  clear hc
  change parity (2 + n) = ((2 + n : Nat) : ZMod 2) + _
  induction n with
  | zero => simpa using firstTwo
  | succ n ih =>
    have forb := section_forbids_self ha hab (c := 2 + n) (by omega)
    have hne : row (2 + n) ≠ 2 + n := by
      intro h
      apply ((section_mex_row ha hb) (2 + n)).1
      apply Or.inl
      change sectionForbidden a b (2 + n) (row (2 + n))
      simpa only [h] using forb
    have event := section_window_parity_step ha hb (2 + n)
    change parity (2 + n + 1) = parity (2 + n) + (if row (2 + n) = 2 + n then 0 else 1) at event
    simp only [Nat.add_succ, event, hne, if_false, ih, Nat.cast_succ]
    abel

/-- It suffices to certify the single window-parity class compatible with the
actual game at the chosen cut. -/
theorem section_period_of_parity_certificate {a b start L rounds : Nat}
    (ha : 0 < a) (hab : a < b) (late : 2 ≤ start) (clock : AdditiveInputClock a b start L)
    (certified : ∀ xs : List Bool, xs.length = a + b →
      windowParity xs = (start : ZMod 2) + (if b = a ^^^ 1 then 1 else 0) →
      let R := run (sectionRoundSchedule a b start L)
      R (R^[rounds] xs) = R^[rounds] xs) :
    ∀ c, start + rounds * L + (a + b) ≤ c → completion a b (c + L) = completion a b c + L := by
  let compatible : Set (List Bool) := {xs | xs.length = a + b ∧
    windowParity xs = (start : ZMod 2) + (if b = a ^^^ 1 then 1 else 0)}
  exact section_period_of_window_certificate ha (by omega) clock compatible
    ⟨List.length_ofFn, section_window_parity ha hab late⟩ (fun xs h => certified xs h.1 h.2)

private theorem head_eq_of_parity {x y : Bool} (rest : List Bool)
    (same : windowParity (x :: rest) = windowParity (y :: rest)) : x = y := by
  have zero : windowParity (false :: rest) = windowParity rest := by
    simp [windowParity, List.count_cons]
  have one : windowParity (true :: rest) = windowParity rest + 1 := by
    simp [windowParity, List.count_cons]
  cases x <;> cases y <;> simp_all

/-- At an even input clock one bit is determined by the other bits throughout
the actual orbit. This halves the finite bound on the number of returns. -/
theorem section_even_clock_sample_bound {a b start L : Nat} (ha : 0 < a) (hab : a < b)
    (late : 2 ≤ start) (even : Even L) (clock : AdditiveInputClock a b start L) :
    ∃ i r : Nat, 0 < r ∧ i + r ≤ 2 ^ (a + b - 1) ∧
      ∀ c, start + i * L + (a + b) ≤ c → completion a b (c + r * L) = completion a b c + r * L := by
  let w := a + b - 1
  have width : w + 1 = a + b := by dsimp [w]; omega
  let cut (n : Nat) := start + n * L
  let encode (n : Nat) (j : Fin w) := decide (completion a b (cut n + (j.val + 1)) < cut n)
  let head (n : Nat) := decide (completion a b (cut n) < cut n)
  let xs (n : Nat) := rowWindow (a + b) (completion a b) (cut n)
  have decompose (n : Nat) : xs n = head n :: List.ofFn (encode n) := by
    simp only [xs, ← width]
    simp [rowWindow, List.ofFn_succ, head, encode]
  have cast_L : (L : ZMod 2) = 0 := by
    obtain ⟨k, rfl⟩ := even
    rw [Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have p (n : Nat) : windowParity (xs n) = (start : ZMod 2) + (if b = a ^^^ 1 then 1 else 0) := by
    have late_cut : 2 ≤ cut n := by dsimp [cut]; omega
    simp [xs, section_window_parity ha hab late_cut, cut, Nat.cast_add, Nat.cast_mul, cast_L]
  have sound (i j : Nat) (same : encode i = encode j) : xs i = xs j := by
    have hp := (p i).trans (p j).symm
    rw [decompose i, decompose j, same] at hp ⊢
    rw [head_eq_of_parity _ hp]
  have inv := section_involutive (a := a) (b := b)
    (by simp [live, Nat.ne_of_gt ha, show b ≠ 0 by omega])
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, w] using
    periodic_forcing_sample_bound (completion a b) (a + b) start L
      (phaseAt (a + b) (sectionForbidden a b)) (section_phase_periodic clock)
      (section_window_step ha (by omega)) inv (section_bounded ha (by omega)) encode sound

end GalesNim
