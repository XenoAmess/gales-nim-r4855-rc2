module

public import OneDependencyCountermodel
public import SymmetricMexMathlib
public import SymmetricMexRecurrence
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace SymmetricMexWindow

def EventuallyAdditive (f : Nat → Nat) : Prop :=
  ∃ start period : Nat, 0 < period ∧ ∀ c, start ≤ c → f (c + period) = f c + period

/-- The displacement sequence starting at a specified cut. -/
def tailDisplacement (row : Nat → Nat) (start : Nat) (i : Nat) : Int :=
  (row (start + i) : Int) - (start + i : Nat)

/-- A periodic displacement tail has minimal period dividing any later additive period. -/
theorem tail_period_dvd_of_eventual {row : Nat → Nat} {cut step : Nat}
    (tail : tailDisplacement row cut ∈ Function.periodicPts tailShift)
    (laterPeriod : ∃ T, OneDependencyCountermodel.PeriodFrom row T step) :
    Function.minimalPeriod tailShift (tailDisplacement row cut) ∣ step := by
  obtain ⟨T, later⟩ := laterPeriod
  apply Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
  apply Function.isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate tail (n := T)
  apply (isPeriodicPt_tailShift_iff _ _).mpr
  intro k
  simp only [tailShift_iterate_apply, tailDisplacement]
  rw [show cut + (k + step + T) = cut + (k + T) + step by omega, later _ (by omega)]
  push_cast
  omega

theorem tailDisplacement_bounded {row : Nat → Nat} {width start : Nat}
    (inverse : ∀ i, row (row i) = i)
    (bound : ∀ x, row x ≤ x + width ∧ x ≤ row x + width) :
    BoundedMatchingTail width (tailDisplacement row start) := by
  constructor
  · intro i
    have h := bound (start + i)
    unfold tailDisplacement
    omega
  · intro i j h
    unfold tailDisplacement at h ⊢
    have mate : row (start + i) = start + j := by omega
    rw [← mate, inverse]
    omega

theorem displacementWindow_tailDisplacement (row : Nat → Nat) (width start i : Nat) :
    displacementWindow width (tailDisplacement row start) i =
      rowWindow width row (start + i) := by
  unfold displacementWindow rowWindow
  apply List.ofFn_inj.mpr
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, tailDisplacement, ← Nat.add_assoc]
  omega

/-- An encoding of the windows sampled every input clock gives an explicit finite return bound. -/
theorem periodic_forcing_sample_bound {α : Type} [Fintype α]
    (row : Nat → Nat) (width start L : Nat)
    (phase : Nat → Phase)
    (clock : Function.Periodic (fun n => phase (start + n)) L)
    (step_rule : ∀ c, step (phase c) (rowWindow width row c) = rowWindow width row (c + 1))
    (inverse : ∀ i, row (row i) = i)
    (bound : ∀ x, row x ≤ x + width ∧ x ≤ row x + width) (encode : Nat → α)
    (sound : ∀ i j, encode i = encode j →
      rowWindow width row (start + i * L) = rowWindow width row (start + j * L)) :
    ∃ i r : Nat, 0 < r ∧ i + r ≤ Fintype.card α ∧
      ∀ c, start + i * L + width ≤ c → row (c + r * L) = row c + r * L := by
  let sample (n : Fin (Fintype.card α + 1)) : α := encode n.val
  have collision : ¬ Function.Injective sample := by
    intro h
    have size := Fintype.card_le_of_injective sample h
    simp only [Fintype.card_fin] at size
    omega
  have same : ∃ i j : Nat, i < j ∧ j ≤ Fintype.card α ∧ encode i = encode j := by
    obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp collision
    have ne : i.val ≠ j.val := fun e => hne (Fin.ext e)
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact ⟨i.val, j.val, lt, by omega, heq⟩
    · exact ⟨j.val, i.val, gt, by omega, heq.symm⟩
  obtain ⟨i, j, hlt, hj, heq⟩ := same
  have samePhase (k : Nat) : phase (start + i * L + k) = phase (start + j * L + k) := by
    have span (t : Nat) : phase (start + t * L + k) = phase (start + k) := by
      induction t with
      | zero => simp
      | succ t ih =>
        have next := clock (t*L+k)
        change phase (start+(t*L+k+L)) = phase (start+(t*L+k)) at next
        rw [show start+(t+1)*L+k=start+(t*L+k+L) by rw [Nat.succ_mul]; omega]
        exact next.trans (by simpa only [Nat.add_assoc] using ih)
    exact (span i).trans (span j).symm
  have windows (k : Nat) :
      rowWindow width row (start + i * L + k) = rowWindow width row (start + j * L + k) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using sound i j heq
    | succ k ih =>
      simp only [Nat.add_succ, ← step_rule, samePhase k, ih]
  have replay (k : Nat) (hk : width ≤ k) :
      tailDisplacement row (start + i * L) k = tailDisplacement row (start + j * L) k :=
    displacement_replay_of_equal_windows (tailDisplacement_bounded inverse bound)
      (tailDisplacement_bounded inverse bound)
      (fun t => by simpa only [displacementWindow_tailDisplacement] using windows t) k hk
  refine ⟨i, j - i, by omega, by omega, ?_⟩
  intro c hc
  let k := c - (start + i * L)
  have h := replay k (by omega)
  have split : j * L = i * L + (j - i) * L := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hlt.le]
  have atI : start + i * L + k = c := by omega
  have atJ : start + j * L + k = c + (j - i) * L := by omega
  unfold tailDisplacement at h
  rw [atI, atJ] at h
  omega

/-- With width `w`, at most `2^w` input rounds suffice to find a repeated window. -/
theorem periodic_forcing_window_bound (row : Nat → Nat) (width start L : Nat)
    (phase : Nat → Phase)
    (clock : Function.Periodic (fun n => phase (start + n)) L)
    (step_rule : ∀ c, step (phase c) (rowWindow width row c) = rowWindow width row (c + 1))
    (inverse : ∀ i, row (row i) = i)
    (bound : ∀ x, row x ≤ x + width ∧ x ≤ row x + width) :
    ∃ i r : Nat, 0 < r ∧ i + r ≤ 2 ^ width ∧
      ∀ c, start + i * L + width ≤ c → row (c + r * L) = row c + r * L := by
  let encode (n : Nat) (j : Fin width) := decide (row (start + n * L + j.val) < start + n * L)
  have sound : ∀ i j, encode i = encode j →
      rowWindow width row (start + i * L) = rowWindow width row (start + j * L) :=
    fun _ _ h => List.ofFn_inj.mpr h
  simpa using periodic_forcing_sample_bound row width start L phase clock step_rule inverse bound encode sound

theorem eventuallyAdditive_of_periodic_forcing (row : Nat → Nat) (width start L : Nat)
    (phase : Nat → Phase) (positive : 0 < L)
    (clock : Function.Periodic (fun n => phase (start + n)) L)
    (step_rule : ∀ c, step (phase c) (rowWindow width row c) = rowWindow width row (c + 1))
    (inverse : ∀ i, row (row i) = i)
    (bound : ∀ x, row x ≤ x + width ∧ x ≤ row x + width) : EventuallyAdditive row := by
  obtain ⟨i, r, hr, _, tail⟩ := periodic_forcing_window_bound row width start L phase
    clock step_rule inverse bound
  exact ⟨start + i * L + width, r * L, Nat.mul_pos hr positive, tail⟩

/-- XOR with a short mask commutes with translation by the enclosing power of two. -/
theorem xor_add_two_pow (b c k : Nat) (short : b < 2 ^ k) :
    b ^^^ (c + 2 ^ k) = (b ^^^ c) + 2 ^ k := by
  let n := 2 ^ k
  have hp : 0 < n := Nat.pow_pos (by decide)
  have hmod : (b ^^^ (c + n)) % n = (b ^^^ c) % n := by
    simp only [n, Nat.xor_mod_two_pow, Nat.add_mod_right]
  have hdiv : (b ^^^ (c + n)) / n = (b ^^^ c) / n + 1 := by
    simp only [n, Nat.xor_div_two_pow, Nat.div_eq_of_lt short, Nat.zero_xor]
    exact Nat.add_div_right c hp
  calc
    _ = (b ^^^ (c + n)) % n + n * ((b ^^^ (c + n)) / n) := (Nat.mod_add_div _ _).symm
    _ = (b ^^^ c) % n + n * ((b ^^^ c) / n + 1) := by rw [hmod, hdiv]
    _ = (b ^^^ c) + 2 ^ k := by rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.mod_add_div]

theorem additive_repeats {row : Nat → Nat} {start period : Nat}
    (tail : ∀ c, start ≤ c → row (c + period) = row c + period) (c : Nat) (hc : start ≤ c) (k : Nat) :
    row (c + k * period) = row c + k * period := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, tail _ (by omega), ih, Nat.add_assoc]

theorem eventuallyAdditive_common (rows : List (Nat → Nat))
    (h : ∀ f ∈ rows, EventuallyAdditive f) :
    ∃ start L : Nat, 0 < L ∧ ∀ f ∈ rows, ∀ c, start ≤ c → f (c + L) = f c + L := by
  induction rows with
  | nil => exact ⟨0, 1, by decide, by simp⟩
  | cons f rows ih =>
    obtain ⟨start, p, hp, part⟩ := h f (by simp)
    obtain ⟨later, q, hq, rest⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    refine ⟨max start later, p * q, Nat.mul_pos hp hq, ?_⟩
    intro g hg c hc
    rcases List.mem_cons.mp hg with rfl | ht
    · simpa [Nat.mul_comm] using additive_repeats part c ((Nat.le_max_left _ _).trans hc) q
    · exact additive_repeats (rest g ht) c ((Nat.le_max_right _ _).trans hc) p

theorem phaseAt_eq_of_offsets {width c x : Nat} {first second : Nat → Nat → Prop}
    (same : ∀ d, first c (c + d) ↔ second x (x + d)) :
    phaseAt width first c = phaseAt width second x := by
  classical
  unfold phaseAt
  congr 1
  · apply Bool.eq_iff_iff.mpr
    simpa using (same 0).not
  · apply List.ofFn_inj.mpr
    funext j
    apply Bool.eq_iff_iff.mpr
    simpa using (same (j.val + 1)).not

end SymmetricMexWindow

namespace GalesNim

open SymmetricMexWindow

/-- The shifted-XOR zero-heap row translates by the enclosing power of two. -/
theorem zero_section_additive_power {b k c : Nat} (hb : 0 < b) (hc : 0 < c)
    (short : b - 1 < 2 ^ k) :
    completion 0 b (c + 2 ^ k) = completion 0 b c + 2 ^ k := by
  let n := 2 ^ k
  have hleft := completion_zero_positive (b - 1) (c - 1)
  have hright := completion_zero_positive (b - 1) (c + n - 1)
  simp only [show b - 1 + 1 = b by omega, show c - 1 + 1 = c by omega,
    show c + n - 1 + 1 = c + n by omega] at hleft hright
  change completion 0 b (c + n) = completion 0 b c + n
  rw [hright, hleft, show c + n - 1 = (c - 1) + n by omega,
    xor_add_two_pow (b - 1) (c - 1) k short, Nat.add_assoc]

/-- The ordinary XOR one-heap row translates by the enclosing power of two. -/
theorem one_section_additive_power {b k c : Nat} (short : b < 2 ^ k) :
    completion 1 b (c + 2 ^ k) = completion 1 b c + 2 ^ k := by
  simp only [completion_one, xor_add_two_pow b c k short]

theorem zero_section_eventually_additive {b : Nat} (hb : 0 < b) :
    EventuallyAdditive (completion 0 b) :=
  ⟨1, 2 ^ (b - 1), Nat.pow_pos (by decide),
    fun _ hc => zero_section_additive_power hb (by omega) (Nat.lt_pow_self (by decide))⟩

/-- A common additive period of all sections obtained by reducing a fixed heap. -/
def AdditiveInputClock (a b start L : Nat) : Prop :=
  (∀ i, i < a → ∀ c, start ≤ c → completion i b (c + L) = completion i b c + L) ∧
  (∀ j, j < b → ∀ c, start ≤ c → completion a j (c + L) = completion a j c + L)

/-- Any iterate of the dependency clock preserves forbidden pairs in the tail. -/
theorem sectionForbidden_clock_iff {a b start L : Nat}
    (clock : AdditiveInputClock a b start L) {c d : Nat} (late : start ≤ c) (n : Nat) :
    sectionForbidden a b (c + n * L) (d + n * L) ↔ sectionForbidden a b c d := by
  unfold sectionForbidden
  constructor
  · rintro (⟨i, hi, he⟩ | ⟨j, hj, he⟩)
    · rw [additive_repeats (clock.1 i hi) c late n] at he
      exact Or.inl ⟨i, hi, Nat.add_right_cancel he⟩
    · rw [additive_repeats (clock.2 j hj) c late n] at he
      exact Or.inr ⟨j, hj, Nat.add_right_cancel he⟩
  · rintro (⟨i, hi, he⟩ | ⟨j, hj, he⟩)
    · exact Or.inl ⟨i, hi, by rw [additive_repeats (clock.1 i hi) c late n, he]⟩
    · exact Or.inr ⟨j, hj, by rw [additive_repeats (clock.2 j hj) c late n, he]⟩

theorem section_phase_periodic {a b start L : Nat} (clock : AdditiveInputClock a b start L) :
    Function.Periodic (fun n => phaseAt (a + b) (sectionForbidden a b) (start + n)) L := by
  intro c
  apply phaseAt_eq_of_offsets
  intro d
  constructor
  · rintro (⟨i, hi, he⟩ | ⟨j, hj, he⟩)
    · have eq := clock.1 i hi (start + c) (by omega)
      exact Or.inl ⟨i, hi, by rw [← Nat.add_assoc, eq] at he; omega⟩
    · have eq := clock.2 j hj (start + c) (by omega)
      exact Or.inr ⟨j, hj, by rw [← Nat.add_assoc, eq] at he; omega⟩
  · rintro (⟨i, hi, he⟩ | ⟨j, hj, he⟩)
    · have eq := clock.1 i hi (start + c) (by omega)
      exact Or.inl ⟨i, hi, by rw [← Nat.add_assoc, eq]; omega⟩
    · have eq := clock.2 j hj (start + c) (by omega)
      exact Or.inr ⟨j, hj, by rw [← Nat.add_assoc, eq]; omega⟩

/-- All sections with at least one positive fixed heap are eventually additively periodic. -/
theorem section_eventually_additive (a b : Nat) (positive : 0 < a + b) :
    EventuallyAdditive (completion a b) := by
  by_cases ha : a = 0
  · subst a
    exact zero_section_eventually_additive (by omega)
  by_cases hb : b = 0
  · subst b
    have swapped : completion a 0 = completion 0 a := by
      funext c
      exact completion_unique_of_live (by simp [live, ha])
        completion_losing (losing_exchange_ab.mpr completion_losing)
    rw [swapped]
    exact zero_section_eventually_additive (by omega)
  let left := List.ofFn (fun i : Fin a => completion i.val b)
  let right := List.ofFn (fun j : Fin b => completion a j.val)
  obtain ⟨start, L, hL, clock⟩ := eventuallyAdditive_common (left ++ right) (by
    intro f hf
    rcases List.mem_append.mp hf with hLeft | hRight
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hLeft
      exact section_eventually_additive i.val b (by omega)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hRight
      exact section_eventually_additive a j.val (by omega))
  have first (i : Nat) (hi : i < a) :
      completion i b ∈ left ++ right :=
    List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩))
  have second (j : Nat) (hj : j < b) :
      completion a j ∈ left ++ right :=
    List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩))
  apply eventuallyAdditive_of_periodic_forcing (completion a b) (a + b) start L
    (phaseAt (a + b) (sectionForbidden a b)) hL
  · exact section_phase_periodic ⟨fun i hi => clock _ (first i hi), fun j hj => clock _ (second j hj)⟩
  · exact section_window_step (by omega) (by omega)
  · exact section_involutive (by simp [live, ha, hb])
  · exact section_bounded (by omega) (by omega)
termination_by a + b
decreasing_by all_goals have := ‹Fin _›.isLt; omega

/-- After both tails have begun, sample the genuine section using one complete input clock. -/
theorem section_sampled_period {a b start L : Nat} (ha : 0 < a) (hb : 0 < b)
    (clock : AdditiveInputClock a b start L)
    (tail : tailDisplacement (completion a b) start ∈ Function.periodicPts tailShift) :
    let phase n := phaseAt (a + b) (sectionForbidden a b) (start + n)
    let s := tailDisplacement (completion a b) start
    Function.minimalPeriod (run (List.ofFn fun j : Fin L => phase j.val))
      (rowWindow (a + b) (completion a b) start) =
        Function.minimalPeriod tailShift s / (Function.minimalPeriod tailShift s).gcd L := by
  dsimp
  have inv := section_involutive (a := a) (b := b)
    (by simp [live, Nat.ne_of_gt ha, Nat.ne_of_gt hb])
  have h := return_period_of_bounded_matching L (a + b)
    (fun n => phaseAt (a + b) (sectionForbidden a b) (start + n))
    (tailDisplacement (completion a b) start) tail (section_phase_periodic clock)
    (tailDisplacement_bounded inv (section_bounded ha hb)) (by
      intro c
      simp only [displacementWindow_tailDisplacement, ← Nat.add_assoc]
      exact section_window_step ha hb (start + c))
  simpa only [displacementWindow_tailDisplacement, Nat.add_zero] using h

theorem section_forbids_self {a b c : Nat} (ha : 0 < a) (hab : a < b) (hc : 2 ≤ c) :
    sectionForbidden a b c c := by
  by_cases h : a = 1
  · subst a
    exact Or.inr ⟨0, by omega, by simp [completion_one]⟩
  · exact Or.inr ⟨a, hab, (losing_iff_completion (by simp [live, Nat.ne_of_gt ha])).mp
      (pairs_losing a c (by omega) hc)⟩

theorem section_phase_forbids_self {a b c : Nat} (ha : 0 < a) (hab : a < b) (hc : 2 ≤ c) :
    (phaseAt (a + b) (sectionForbidden a b) c).selfAllowed = false := by
  classical
  simp [phaseAt, section_forbids_self ha hab hc]

/-- The signed-cycle restrictions apply to the actual off-diagonal section after its tail begins. -/
theorem section_signed_cycles {a b start L : Nat} (ha : 0 < a) (hab : a < b)
    (later : 2 ≤ start) (clock : AdditiveInputClock a b start L)
    (tail : tailDisplacement (completion a b) start ∈ Function.periodicPts tailShift) :
    let schedule := List.ofFn fun j : Fin L => phaseAt (a + b) (sectionForbidden a b) (start + j.val)
    let xs := rowWindow (a + b) (completion a b) start
    let s := tailDisplacement (completion a b) start
    let p := Function.minimalPeriod tailShift s
    let m := p / p.gcd L
    let d := (varyingColumns (orbitColumns schedule xs m)).length
    ∃ (next : Equiv.Perm (Fin d)) (flip : Fin d → Bool),
      (∀ q : CoordinateCycle next, 0 < coordinateCycleLength next q) ∧
      (∑ q : CoordinateCycle next, coordinateCycleLength next q) = d ∧
      (m ∣ Finset.univ.lcm fun q : CoordinateCycle next =>
        coordinateCycleLength next q * (if cycleFlip next flip q.out (coordinateCycleLength next q) then 2 else 1)) ∧
      Nat.ModEq 2 (Finset.univ.filter fun q : CoordinateCycle next =>
        cycleFlip next flip q.out (coordinateCycleLength next q)).card L := by
  classical
  let schedule := List.ofFn fun j : Fin L => phaseAt (a + b) (sectionForbidden a b) (start + j.val)
  let xs := rowWindow (a + b) (completion a b) start
  have hx : 0 < xs.length := by simpa [xs, rowWindow] using (show 0 < a + b by omega)
  have hp : 0 < Function.minimalPeriod tailShift (tailDisplacement (completion a b) start) :=
    Function.minimalPeriod_pos_of_mem_periodicPts tail
  have hsample := section_sampled_period ha (show 0 < b by omega) clock tail
  dsimp at hsample
  have hxper : xs ∈ Function.periodicPts (run schedule) := by
    apply Function.minimalPeriod_pos_iff_mem_periodicPts.mp
    change 0 < Function.minimalPeriod (run schedule) xs
    rw [hsample]
    exact Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hp)
  obtain ⟨next, flip, lengths, sum, order, parity⟩ := recurrent_window_cycle_structure schedule xs hxper
  have hself : ∀ phase ∈ schedule, phase.selfAllowed = false := by
    intro phase h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    exact section_phase_forbids_self ha hab (by omega)
  have hpclock : schedule.length = L := List.length_ofFn
  have result := parity hx hself
  rw [hpclock] at result
  dsimp only
  rw [← hsample]
  exact ⟨next, flip, lengths, sum, order, result⟩

end GalesNim
