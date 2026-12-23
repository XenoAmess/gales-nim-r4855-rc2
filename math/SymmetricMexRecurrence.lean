module

public import GalesNimBounds
public import SymmetricMexWindow
public import Mathlib.Data.List.GetD

@[expose] public section

namespace SymmetricMexWindow

private theorem place_first (allowed occupied : List Bool) (k : Nat)
    (sameLength : allowed.length = occupied.length) (bound : k ≤ occupied.length)
    (earlier : ∀ j, j < k → allowed.getD j false = false ∨ occupied.getD j false = true)
    (chosen : k < occupied.length → allowed.getD k false = true ∧ occupied.getD k false = false) :
    place true allowed occupied = (occupied ++ [false]).set k true := by
  induction occupied generalizing allowed k with
  | nil =>
    have hk : k = 0 := by simpa using bound
    subst k
    rfl
  | cons q qs ih =>
    cases allowed with
    | nil => simp at sameLength
    | cons a as =>
      have hlen : as.length = qs.length := Nat.succ.inj sameLength
      cases k with
      | zero =>
        have tip := chosen (Nat.succ_pos _)
        change a = true ∧ q = false at tip
        obtain ⟨rfl, rfl⟩ := tip
        simp [place, List.set, place_without_carry]
      | succ k =>
        have head := earlier 0 (Nat.succ_pos _)
        change a = false ∨ q = true at head
        have suffix := ih as k hlen (by simpa using bound)
          (fun j hj => by simpa [List.getD] using earlier (j + 1) (Nat.succ_lt_succ hj))
          (fun hk => by simpa [List.getD] using chosen (Nat.succ_lt_succ hk))
        rcases head with rfl | rfl
        · simp [place, List.set, suffix]
        · cases a <;> simp [place, List.set, suffix]

/-- The forbidden options consist of the external relation and the previous row outputs. -/
def MexRow (row : Nat → Nat) (forbidden : Nat → Nat → Prop) : Prop :=
  ∀ x, GalesNim.IsMex (fun y => forbidden x y ∨ ∃ z, z < x ∧ row z = y) (row x)

theorem mexRow_self_iff {row : Nat → Nat} {forbidden : Nat → Nat → Prop}
    (rule : MexRow row forbidden) (inverse : ∀ i, row (row i) = i) (c : Nat) :
    row c = c ↔ ¬ forbidden c c ∧ ¬ row c < c := by
  constructor
  · intro h
    refine ⟨fun hb => (rule c).1 (Or.inl ?_), by omega⟩
    simpa [h] using hb
  · rintro ⟨allowed, free⟩
    by_contra h
    have smaller : c < row c := by omega
    rcases (rule c).2 c smaller with blocked | ⟨z, earlier, mate⟩
    · exact allowed blocked
    · apply free
      have same : row c = z := (congrArg row mate).symm.trans (inverse z)
      exact same.symm ▸ earlier

def rowWindow (width : Nat) (row : Nat → Nat) (cut : Nat) : List Bool :=
  List.ofFn fun j : Fin width => decide (row (cut + j.val) < cut)

noncomputable def phaseAt (width : Nat) (forbidden : Nat → Nat → Prop) (cut : Nat) : Phase := by
  classical
  exact ⟨decide (¬ forbidden cut cut),
    List.ofFn fun j : Fin (width - 1) => decide (¬ forbidden cut (cut + (j.val + 1)))⟩

private def positiveOccupancy (w : Nat) (row : Nat → Nat) (cut : Nat) : List Bool :=
  List.ofFn fun j : Fin w => decide (row (cut + (j.val + 1)) < cut)

private theorem rowWindow_succ_width (w : Nat) (row : Nat → Nat) (cut : Nat) :
    rowWindow (w + 1) row cut = decide (row cut < cut) :: positiveOccupancy w row cut := by
  simp [rowWindow, positiveOccupancy, List.ofFn_succ]

private theorem base_getElem (w : Nat) (row : Nat → Nat) (cut i : Nat)
    (bound : ∀ x, x ≤ row x + (w + 1))
    (hi : i < (positiveOccupancy w row cut ++ [false]).length) :
    (positiveOccupancy w row cut ++ [false])[i] = decide (row (cut + (i + 1)) < cut) := by
  have hlength : (positiveOccupancy w row cut).length = w := List.length_ofFn
  by_cases h : i < w
  · rw [List.getElem_append_left (by simpa [hlength] using h)]
    simp [positiveOccupancy]
  · have he : i = w := by simp [hlength] at hi; omega
    subst i
    rw [List.getElem_append_right (by omega)]
    simp [hlength, show ¬ row (cut + (w + 1)) < cut from by have := bound (cut + (w + 1)); omega]

private theorem rowWindow_after (w : Nat) (row : Nat → Nat) (cut : Nat)
    (inverse : ∀ i, row (row i) = i)
    (bound : ∀ x, row x ≤ x + (w + 1) ∧ x ≤ row x + (w + 1)) :
    rowWindow (w + 1) row (cut + 1) =
      let base := positiveOccupancy w row cut ++ [false]
      if cut < row cut then base.set (row cut - (cut + 1)) true else base := by
  let base := positiveOccupancy w row cut ++ [false]
  have hlen : base.length = w + 1 := by simp [base, positiveOccupancy]
  have hlen' : (rowWindow (w + 1) row (cut + 1)).length = w + 1 := List.length_ofFn
  have neighbor (i : Nat) : row (cut + (i + 1)) < cut + 1 ↔
      row (cut + (i + 1)) < cut ∨ row cut = cut + (i + 1) := by
    constructor
    · intro h
      by_cases below : row (cut + (i + 1)) < cut
      · exact Or.inl below
      · right
        have hmate : row (cut + (i + 1)) = cut := by omega
        exact (congrArg row hmate).symm.trans (inverse _)
    · intro h
      rcases h with below | same
      · omega
      · rw [← same, inverse]
        omega
  classical
  by_cases forward : cut < row cut
  · simp only [forward, if_true]
    change rowWindow (w + 1) row (cut + 1) = base.set (row cut - (cut + 1)) true
    apply List.ext_getElem (by rw [hlen', List.length_set, hlen])
    intro i hi hj
    rw [List.getElem_set, base_getElem w row cut i (fun x => (bound x).2)]
    simp only [rowWindow, List.getElem_ofFn, Nat.add_right_comm cut 1 i, Nat.add_assoc, Nat.add_comm 1 i]
    by_cases hk : row cut - (cut + 1) = i
    · have hf : row cut = cut + (i + 1) := by omega
      simp only [if_pos hk]
      simp [neighbor i, hf]
    · have hf : row cut ≠ cut + (i + 1) := by omega
      simp [hk, neighbor i, hf]
  · simp only [forward, if_false]
    apply List.ext_getElem (hlen'.trans hlen.symm)
    intro i hi hj
    rw [base_getElem w row cut i (fun x => (bound x).2)]
    simp only [rowWindow, List.getElem_ofFn, Nat.add_right_comm cut 1 i, Nat.add_assoc, Nat.add_comm 1 i]
    have hf : row cut ≠ cut + (i + 1) := by omega
    simp [neighbor i, hf]

/-- The Boolean window step is the exact update for a bounded involutive mex row. -/
theorem mexRow_step (w : Nat) {row : Nat → Nat} {forbidden : Nat → Nat → Prop}
    (rule : MexRow row forbidden) (inverse : ∀ i, row (row i) = i)
    (bound : ∀ x, row x ≤ x + (w + 1) ∧ x ≤ row x + (w + 1)) (cut : Nat) :
    step (phaseAt (w + 1) forbidden cut) (rowWindow (w + 1) row cut) =
      rowWindow (w + 1) row (cut + 1) := by
  classical
  have prior (y : Nat) : (∃ z, z < cut ∧ row z = y) ↔ row y < cut := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [inverse] using hz
    · intro h
      exact ⟨row y, h, inverse y⟩
  have unblocked : ¬ forbidden cut (row cut) ∧ ¬ row (row cut) < cut :=
    ⟨fun h => (rule cut).1 (Or.inl h), fun h => (rule cut).1 (Or.inr ((prior _).mpr h))⟩
  have smaller (y : Nat) (hy : y < row cut) : forbidden cut y ∨ row y < cut := by
    exact ((rule cut).2 y hy).imp id (prior y).mp
  rw [rowWindow_succ_width, rowWindow_after w row cut inverse bound]
  by_cases occupied : row cut < cut
  · have hf : ¬ cut < row cut := by omega
    simp [step, occupied, hf, place_without_carry]
  · by_cases selfForbidden : forbidden cut cut
    · have forward : cut < row cut := by
        by_cases same : row cut = cut
        · exact (unblocked.1 (same.symm ▸ selfForbidden)).elim
        · omega
      let k := row cut - (cut + 1)
      have upper := (bound cut).1
      have hk : k ≤ w := by omega
      have mate : row cut = cut + (k + 1) := by omega
      have hallowed : ((phaseAt (w + 1) forbidden cut).allowed).length = w := by simp [phaseAt]
      have hocc : (positiveOccupancy w row cut).length = w := List.length_ofFn
      have allowedAt (j : Nat) (hj : j < w) : (phaseAt (w + 1) forbidden cut).allowed.getD j false =
          decide (¬ forbidden cut (cut + (j + 1))) := by
        have hindex : j < (phaseAt (w + 1) forbidden cut).allowed.length := by simpa [hallowed] using hj
        simp [List.getD, List.getElem?_eq_getElem hindex, phaseAt, hj]
      have occupiedAt (j : Nat) (hj : j < w) : (positiveOccupancy w row cut).getD j false =
          decide (row (cut + (j + 1)) < cut) := by
        have hindex : j < (positiveOccupancy w row cut).length := by simpa [hocc] using hj
        simp [List.getD, List.getElem?_eq_getElem hindex, positiveOccupancy, hj]
      simp only [forward, if_true, occupied, decide_false, step, Bool.not_false]
      have selfBit : (phaseAt (w + 1) forbidden cut).selfAllowed = false := by
        simp [phaseAt, selfForbidden]
      simp only [selfBit, Bool.false_eq_true, if_false]
      apply place_first _ _ k (hallowed.trans hocc.symm) (by simpa [hocc] using hk)
      · intro j hj
        rw [allowedAt j (by omega), occupiedAt j (by omega)]
        have options := smaller (cut + (j + 1)) (by omega)
        rcases options with blocked | already
        · exact Or.inl (by simp [blocked])
        · exact Or.inr (by simp [already])
      · intro hj
        rw [hocc] at hj
        rw [allowedAt k hj, occupiedAt k hj, ← mate]
        simp [unblocked.1, unblocked.2]
    · have fwd : ¬ cut < row cut := by
        intro hl
        rcases smaller cut hl with hb | ho
        · exact selfForbidden hb
        · exact occupied ho
      have selfBit : (phaseAt (w + 1) forbidden cut).selfAllowed = true := by
        simp [phaseAt, selfForbidden]
      simp [step, selfBit, fwd, place_without_carry]

end SymmetricMexWindow

namespace GalesNim

open SymmetricMexWindow

/-- The external exclusions in a section come from reducing either fixed heap. -/
def sectionForbidden (a b c d : Nat) : Prop :=
  (∃ i, i < a ∧ d = completion i b c) ∨ (∃ j, j < b ∧ d = completion a j c)

theorem section_mex_row {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    MexRow (completion a b) (sectionForbidden a b) := by
  intro c
  have h : 2 ≤ live a + live b + live c := by simp [live, Nat.ne_of_gt ha, Nat.ne_of_gt hb]
  simpa only [IsMex, sectionForbidden, or_assoc, eq_comm] using (completion_mex h)

theorem section_window_step {a b : Nat} (ha : 0 < a) (hb : 0 < b) (c : Nat) :
    step (phaseAt (a + b) (sectionForbidden a b) c) (rowWindow (a + b) (completion a b) c) =
      rowWindow (a + b) (completion a b) (c + 1) := by
  let w := a + b - 1
  have hwidth : w + 1 = a + b := by dsimp [w]; omega
  have hinverse := section_involutive (a := a) (b := b)
    (by simp [live, Nat.ne_of_gt ha, Nat.ne_of_gt hb])
  rw [← hwidth]
  exact mexRow_step w (section_mex_row ha hb) hinverse
    (fun x => by simpa only [hwidth] using section_bounded ha hb x) c

end GalesNim
