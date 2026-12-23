module

public import GalesNimBoundary
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace GalesNim

private theorem xor_le_sum (a b : Nat) : a ^^^ b ≤ a + b := by
  by_cases zero : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb]
  have half := xor_le_sum (a / 2) (b / 2)
  have low : a % 2 ^^^ b % 2 ≤ a % 2 + b % 2 := by
    have left : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have right : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases left with l | l <;> rcases right with r | r <;> rw [l, r] <;> decide
  have split := Nat.mod_add_div (a ^^^ b) 2
  change (a ^^^ b) % 2 ^ 1 + 2 ^ 1 * ((a ^^^ b) / 2 ^ 1) = _ at split
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow] at split
  change (a % 2 ^^^ b % 2) + 2 * (a / 2 ^^^ b / 2) = a ^^^ b at split
  omega
termination_by a + b
decreasing_by omega

private theorem completion_zero_sum {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    completion 0 a b ≤ a + b - 1 := by
  have formula := completion_zero_positive (a - 1) (b - 1)
  rw [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] at formula
  have bound := xor_le_sum (a - 1) (b - 1)
  omega

/-- With at least two positive fixed heaps, the sum of fixed heaps minus
one is never blocked when all three are positive. The one-zero cases
supply the base of the induction. -/
theorem completion_sum_bound {a b c : Nat} (two : 2 ≤ live a + live b + live c) :
    completion a b c ≤ a + b + c - 1 := by
  by_cases az : a = 0
  · subst a
    have pos : 0 < b ∧ 0 < c := by
      by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [live, hb, hc] at two ⊢
      exact ⟨Nat.pos_of_ne_zero hb, Nat.pos_of_ne_zero hc⟩
    simpa using completion_zero_sum pos.1 pos.2
  by_cases bz : b = 0
  · subst b
    have cp : 0 < c := by
      by_cases cz : c = 0
      · simp [live, az, cz] at two
      · exact Nat.pos_of_ne_zero cz
    have eq := (losing_iff_completion (a := a) (b := 0) (c := c) (by simp [live, az, cp.ne'])).mp
      (losing_exchange_ab.mp (completion_losing (a := 0) (b := a) (c := c)))
    rw [← eq]
    simpa using completion_zero_sum (Nat.pos_of_ne_zero az) cp
  by_cases cz : c = 0
  · subst c
    have eq := (losing_iff_completion (a := a) (b := b) (c := 0) (by simp [live, az, bz])).mp
      (losing_exchange_bc.mp (losing_exchange_ab.mp (completion_losing (a := 0) (b := a) (c := b))))
    rw [← eq]
    simpa using completion_zero_sum (Nat.pos_of_ne_zero az) (Nat.pos_of_ne_zero bz)
  apply Nat.le_of_not_gt
  intro upper
  rcases (completion_mex two).2 (a + b + c - 1) upper with ⟨i, hi, eq⟩ | ⟨j, hj, eq⟩ | ⟨k, hk, eq⟩
  · have prev := completion_sum_bound (a := i) (b := b) (c := c)
      (by simp [live, bz, cz])
    omega
  · have prev := completion_sum_bound (a := a) (b := j) (c := c)
      (by simp [live, az, cz])
    omega
  · have prev := completion_sum_bound (a := a) (b := b) (c := k)
      (by simp [live, az, bz])
    omega
termination_by a + b + c
decreasing_by all_goals omega

/-- The displacement bound is one less than the sum of the fixed heaps. -/
theorem section_bounded_sharp {a b : Nat} (ha : 0 < a) (hb : 0 < b) (c : Nat) :
    completion a b c ≤ c + (a + b - 1) ∧ c ≤ completion a b c + (a + b - 1) := by
  have upper (n : Nat) : completion a b n ≤ n + (a + b - 1) := by
    have direct := completion_sum_bound (a := a) (b := b) (c := n) (by simp [live, ha.ne', hb.ne'])
    omega
  have inverse := section_involutive (a := a) (b := b) (by simp [live, ha.ne', hb.ne']) c
  have lower := upper (completion a b c)
  rw [inverse] at lower
  exact ⟨upper c, lower⟩

theorem section_bounded {a b : Nat} (ha : 0 < a) (hb : 0 < b) (c : Nat) :
    completion a b c ≤ c + (a + b) ∧ c ≤ completion a b c + (a + b) := by
  have tight := section_bounded_sharp ha hb c
  omega

theorem section_bound_attained_at_zero (b : Nat) : completion 1 b 0 = 1 + b - 1 := by
  simp [completion_one]

theorem losing_exchange_pairs {a b c d : Nat} :
    Losing ⟨a, b, c, d⟩ ↔ Losing ⟨c, d, a, b⟩ :=
  losing_exchange_bc.trans (losing_exchange_ab.trans (losing_exchange_cd.trans losing_exchange_bc))

private theorem boundary_pair_losing (v : Nat) (hv : 0 < v) : Losing ⟨0, 1, v, v⟩ := by
  have eq := completion_zero_positive 0 (v - 1)
  simp only [Nat.zero_add, Nat.zero_xor] at eq
  have hleft : v - 1 + 1 = v := by omega
  have hright : 1 + (v - 1) = v := by omega
  rw [hleft, hright] at eq
  exact (losing_iff_completion (by simp [live, Nat.ne_of_gt hv])).mpr eq.symm

private theorem split_pair_winning {z u v : Nat} (h : z < u) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (mirror : 2 ≤ z → Losing ⟨z, z, v, v⟩) : ¬ Losing ⟨z, u, v, v⟩ := by
  intro hp
  rw [Losing] at hp
  have hv0 : v ≠ 0 := by omega
  have legal : active ⟨z, u, v, v⟩ := by
    simp [active, live, hv0]
  have hm (j : Nat) (hj : j < u) : Move ⟨z, u, v, v⟩ ⟨z, j, v, v⟩ :=
    ⟨legal, Or.inr (Or.inl ⟨rfl, hj, rfl, rfl⟩)⟩
  by_cases hz : 2 ≤ z
  · exact hp _ (hm z h) (mirror hz)
  · have cases_z : z = 0 ∨ z = 1 := by omega
    rcases cases_z with rfl | rfl
    · exact hp _ (hm 1 (by omega)) (boundary_pair_losing v (by omega))
    · exact hp _ (hm 0 (by omega)) (losing_exchange_ab.mp (boundary_pair_losing v (by omega)))

theorem pairs_losing (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) : Losing ⟨a, a, b, b⟩ := by
  rw [Losing]
  rintro ⟨i, j, k, l⟩ hm hp
  have hstep := hm.2
  change (i < a ∧ j = a ∧ k = b ∧ l = b) ∨ (i = a ∧ j < a ∧ k = b ∧ l = b) ∨
    (i = a ∧ j = a ∧ k < b ∧ l = b) ∨ (i = a ∧ j = a ∧ k = b ∧ l < b) at hstep
  rcases hstep with ⟨hi, hj, hk, hl⟩ | ⟨hi, hj, hk, hl⟩ | ⟨hi, hj, hk, hl⟩ | ⟨hi, hj, hk, hl⟩
  · subst j k l
    exact split_pair_winning hi ha hb (fun h => pairs_losing i b h hb) hp
  · subst i k l
    exact split_pair_winning hj ha hb (fun h => pairs_losing j b h hb) (losing_exchange_ab.mp hp)
  · subst i j l
    exact split_pair_winning hk hb ha (fun h => pairs_losing k a h ha) (losing_exchange_pairs.mp hp)
  · subst i j k
    exact split_pair_winning hl hb ha (fun h => pairs_losing l a h ha)
      (losing_exchange_ab.mp (losing_exchange_pairs.mp hp))
termination_by a + b
decreasing_by all_goals simp_all <;> omega

theorem section_ne_self {a b c : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a ≠ b)
    (hc : 2 ≤ c) : completion a b c ≠ c := by
  intro h
  have hp := completion_losing (a := a) (b := b) (c := c)
  rw [h] at hp
  rw [Losing] at hp
  have legal : active ⟨a, b, c, c⟩ := by simp [active, live, show c ≠ 0 by omega]
  rcases Nat.lt_or_gt_of_ne hab with hab | hba
  · exact hp ⟨a, a, c, c⟩ ⟨legal, Or.inr (Or.inl ⟨rfl, hab, rfl, rfl⟩)⟩ (pairs_losing a c ha hc)
  · exact hp ⟨b, b, c, c⟩ ⟨legal, Or.inl ⟨hba, rfl, rfl, rfl⟩⟩ (pairs_losing b c hb hc)

end GalesNim
