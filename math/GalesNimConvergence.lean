module

public import GalesNimPeriods

@[expose] public section

namespace GalesNim

open SymmetricMexWindow

private theorem scan_section {a b : Nat} (ha : 0 < a) (hb : 0 < b) (k c : Nat) :
    run (List.ofFn fun j : Fin k => phaseAt (a + b) (sectionForbidden a b) (c + j.val))
      (rowWindow (a + b) (completion a b) c) =
        rowWindow (a + b) (completion a b) (c + k) := by
  induction k generalizing c with
  | zero => simp [run]
  | succ k ih =>
    simp only [List.ofFn_succ, Fin.val_zero, Nat.add_zero, run, section_window_step ha hb, Fin.val_succ]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (c + 1)

private theorem phase_period_nat_multiple {phase : Nat → Phase} {L : Nat}
    (clock : Function.Periodic phase L) (n j : Nat) : phase (j + n * L) = phase j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, clock]
    exact ih

noncomputable def sectionRoundSchedule (a b start L : Nat) : List Phase :=
  List.ofFn fun j : Fin L => phaseAt (a + b) (sectionForbidden a b) (start + j.val)

theorem sample_section_window {a b start L : Nat} (ha : 0 < a) (hb : 0 < b)
    (clock : AdditiveInputClock a b start L) (n : Nat) :
    ((run (sectionRoundSchedule a b start L))^[n]) (rowWindow (a + b) (completion a b) start) =
      rowWindow (a + b) (completion a b) (start + n * L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have timed := phase_period_nat_multiple (section_phase_periodic clock) n
    have same : (List.ofFn fun j : Fin L =>
        phaseAt (a + b) (sectionForbidden a b) (start + n * L + j.val)) =
          sectionRoundSchedule a b start L := by
      apply List.ofFn_inj.mpr
      funext j
      simpa only [sectionRoundSchedule, Nat.add_assoc, Nat.add_comm (n * L)] using timed j.val
    rw [← same, scan_section ha hb, Nat.succ_mul, Nat.add_assoc]

/-- One verified return of a true section window at the input clock implies
the same additive period after the old partners have left the window. -/
theorem section_period_of_return {a b start L : Nat} (ha : 0 < a) (hb : 0 < b)
    (clock : AdditiveInputClock a b start L)
    (windowReturn : run (sectionRoundSchedule a b start L) (rowWindow (a + b) (completion a b) start) =
      rowWindow (a + b) (completion a b) start) :
    ∀ c, start + (a + b) ≤ c → completion a b (c + L) = completion a b c + L := by
  have equal (k : Nat) : rowWindow (a + b) (completion a b) (start + L + k) =
      rowWindow (a + b) (completion a b) (start + k) := by
    induction k with
    | zero =>
      simpa using (sample_section_window ha hb clock 1).symm.trans windowReturn
    | succ k ih =>
      simp only [Nat.add_succ, ← section_window_step ha hb, ih]
      have hp := section_phase_periodic clock k
      rw [show start + L + k = start + (k + L) by omega]
      exact congrArg (fun phase => step phase (rowWindow (a + b) (completion a b) (start + k))) hp
  have inv := section_involutive (a := a) (b := b)
    (by simp [live, Nat.ne_of_gt ha, Nat.ne_of_gt hb])
  have matching (t : Nat) : BoundedMatchingTail (a + b) (tailDisplacement (completion a b) t) :=
    tailDisplacement_bounded inv (section_bounded ha hb)
  intro c hc
  let k := c - start
  have h := displacement_replay_of_equal_windows (matching (start + L)) (matching start)
    (fun t => by simpa only [displacementWindow_tailDisplacement] using equal t) k (by omega)
  unfold tailDisplacement at h
  rw [show start + L + k = c + L by omega, show start + k = c by omega] at h
  omega

/-- A finite replay can certify that a section inherits its input clock.
The certificate may cover any set containing the genuine starting window. -/
theorem section_period_of_window_certificate {a b start L rounds : Nat} (ha : 0 < a) (hb : 0 < b)
    (clock : AdditiveInputClock a b start L)
    (candidates : Set (List Bool)) (includes : rowWindow (a + b) (completion a b) start ∈ candidates)
    (certified : ∀ xs ∈ candidates, let R := run (sectionRoundSchedule a b start L)
      R (R^[rounds] xs) = R^[rounds] xs) :
    ∀ c, start + rounds * L + (a + b) ≤ c → completion a b (c + L) = completion a b c + L := by
  let later := start + rounds * L
  have hclock : AdditiveInputClock a b later L :=
    ⟨fun i hi c hc => clock.1 i hi c (by omega), fun j hj c hc => clock.2 j hj c (by omega)⟩
  have hschedule : sectionRoundSchedule a b later L = sectionRoundSchedule a b start L := by
    apply List.ofFn_inj.mpr
    funext j
    have periodic := phase_period_nat_multiple (section_phase_periodic clock) rounds
    simpa only [sectionRoundSchedule, later, Nat.add_assoc, Nat.add_comm (rounds * L)] using periodic j.val
  apply section_period_of_return ha hb hclock
  rw [hschedule, ← sample_section_window ha hb clock rounds]
  exact certified _ includes

theorem section_period_dvd_of_window_certificate {a b start L rounds : Nat} (ha : 0 < a) (hb : 0 < b)
    (clock : AdditiveInputClock a b start L)
    (tail : tailDisplacement (completion a b) start ∈ Function.periodicPts tailShift)
    (candidates : Set (List Bool)) (includes : rowWindow (a + b) (completion a b) start ∈ candidates)
    (certified : ∀ xs ∈ candidates, let R := run (sectionRoundSchedule a b start L)
      R (R^[rounds] xs) = R^[rounds] xs) :
    Function.minimalPeriod tailShift (tailDisplacement (completion a b) start) ∣ L := by
  apply Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
  apply Function.isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate tail (n := rounds * L + (a + b))
  apply (isPeriodicPt_tailShift_iff _ _).mpr
  intro k
  simp only [tailShift_iterate_apply, tailDisplacement]
  have hp := section_period_of_window_certificate ha hb clock candidates includes certified
    (start + (k + (rounds * L + (a + b)))) (by omega)
  rw [show start + (k + L + (rounds * L + (a + b))) =
      start + (k + (rounds * L + (a + b))) + L by omega, hp]
  push_cast
  omega

end GalesNim
