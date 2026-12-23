module

public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Hamming distance in bounded symmetric mex windows

A schedule labels the positive positions in the window that may receive a new
partner. The first missing label is treated as forbidden. The endpoint just
outside the window is always vacant and permitted, so its updated occupancy
is the carry left after the scan.
-/

namespace SymmetricMexWindow

def bitDistance (a b : Bool) : Nat := if a = b then 0 else 1

def distance : List Bool → List Bool → Nat
  | [], ys => ys.length
  | x :: xs, [] => (x :: xs).length
  | x :: xs, y :: ys => bitDistance x y + distance xs ys

theorem bitDistance_compl (a b : Bool) : bitDistance (!a) (!b) = bitDistance a b := by
  cases a <;> cases b <;> decide

theorem comparator_nonexpanding (h q h' q' : Bool) :
    bitDistance (h && q) (h' && q') + bitDistance (h || q) (h' || q') ≤
      bitDistance h h' + bitDistance q q' := by
  cases h <;> cases q <;> cases h' <;> cases q' <;> decide

def place (carry : Bool) (allowed : List Bool) : List Bool → List Bool
  | [] => [carry]
  | q :: qs =>
    match allowed with
    | true :: rest => (carry || q) :: place (carry && q) rest qs
    | false :: rest => q :: place carry rest qs
    | [] => q :: place carry [] qs

theorem place_length (carry : Bool) (allowed qs : List Bool) :
    (place carry allowed qs).length = qs.length + 1 := by
  induction qs generalizing carry allowed with
  | nil => rfl
  | cons q qs ih =>
    cases allowed with
    | nil => simp [place, ih]
    | cons cell rest => cases cell <;> simp [place, ih]

theorem place_without_carry (allowed qs : List Bool) :
    place false allowed qs = qs ++ [false] := by
  induction qs generalizing allowed with
  | nil => rfl
  | cons q qs ih =>
    cases allowed with
    | nil => simp [place, ih]
    | cons cell rest => cases cell <;> simp [place, ih]

theorem place_nonexpanding (h h' : Bool) (allowed xs ys : List Bool)
    (hw : xs.length = ys.length) :
    distance (place h allowed xs) (place h' allowed ys) ≤
      bitDistance h h' + distance xs ys := by
  induction xs generalizing h h' allowed ys with
  | nil =>
    cases ys with
    | nil => simp [place, distance]
    | cons y ys => simp at hw
  | cons x xs ih =>
    cases ys with
    | nil => simp at hw
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using hw
      cases allowed with
      | nil =>
        have hi := ih h h' [] ys ht
        simp only [place, distance]
        omega
      | cons cell rest =>
        cases cell with
        | false =>
          have hi := ih h h' rest ys ht
          simp only [place, distance]
          omega
        | true =>
          have hi := ih (h && x) (h' && y) rest ys ht
          have hc := comparator_nonexpanding h x h' y
          simp only [place, distance]
          omega

structure Phase where
  selfAllowed : Bool
  allowed : List Bool

def step (phase : Phase) : List Bool → List Bool
  | [] => []
  | q :: qs =>
    if phase.selfAllowed then place false [] qs else place (!q) phase.allowed qs

theorem step_length (phase : Phase) (qs : List Bool) : (step phase qs).length = qs.length := by
  cases qs with
  | nil => rfl
  | cons q qs =>
    cases hs : phase.selfAllowed <;> simp [step, hs, place_length]

theorem step_nonexpanding (phase : Phase) (xs ys : List Bool) (hw : xs.length = ys.length) :
    distance (step phase xs) (step phase ys) ≤ distance xs ys := by
  cases xs with
  | nil =>
    cases ys with
    | nil => exact Nat.le_refl _
    | cons y ys => simp at hw
  | cons x xs =>
    cases ys with
    | nil => simp at hw
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using hw
      cases hs : phase.selfAllowed with
      | false =>
        simpa [step, hs, distance, bitDistance_compl] using
          place_nonexpanding (!x) (!y) phase.allowed xs ys ht
      | true =>
        have hi := place_nonexpanding false false [] xs ys ht
        simp only [bitDistance, ↓reduceIte, Nat.zero_add] at hi
        simp only [step, hs, ↓reduceIte, distance]
        omega

def run : List Phase → List Bool → List Bool
  | [], xs => xs
  | phase :: phases, xs => run phases (step phase xs)

theorem run_length (phases : List Phase) (xs : List Bool) :
    (run phases xs).length = xs.length := by
  induction phases generalizing xs with
  | nil => rfl
  | cons phase phases ih => simp [run, ih, step_length]

theorem run_append (first last : List Phase) (xs : List Bool) :
    run (first ++ last) xs = run last (run first xs) := by
  induction first generalizing xs with
  | nil => rfl
  | cons phase first ih => simp [run, ih]

theorem run_nonexpanding (phases : List Phase) (xs ys : List Bool)
    (hw : xs.length = ys.length) : distance (run phases xs) (run phases ys) ≤ distance xs ys := by
  induction phases generalizing xs ys with
  | nil => exact Nat.le_refl _
  | cons phase phases ih =>
    have ht : (step phase xs).length = (step phase ys).length := by simpa [step_length] using hw
    exact Nat.le_trans (ih (step phase xs) (step phase ys) ht) (step_nonexpanding phase xs ys hw)

def rounds (phases : List Phase) : Nat → List Bool → List Bool
  | 0, xs => xs
  | n + 1, xs => rounds phases n (run phases xs)

theorem rounds_length (phases : List Phase) (n : Nat) (xs : List Bool) :
    (rounds phases n xs).length = xs.length := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [rounds, ih, run_length]

theorem rounds_nonexpanding (phases : List Phase) (n : Nat) (xs ys : List Bool)
    (hw : xs.length = ys.length) :
    distance (rounds phases n xs) (rounds phases n ys) ≤ distance xs ys := by
  induction n generalizing xs ys with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have ht : (run phases xs).length = (run phases ys).length := by simpa [run_length] using hw
    exact Nat.le_trans (ih (run phases xs) (run phases ys) ht) (run_nonexpanding phases xs ys hw)

theorem rounds_add (phases : List Phase) (m n : Nat) (xs : List Bool) :
    rounds phases (m + n) xs = rounds phases n (rounds phases m xs) := by
  induction m generalizing xs with
  | zero => simp [rounds]
  | succ m ih => rw [Nat.succ_add, rounds, rounds, ih]

theorem rounds_mul_of_fixed (phases : List Phase) (m n : Nat) (xs : List Bool)
    (h : rounds phases m xs = xs) : rounds phases (m * n) xs = xs := by
  induction n with
  | zero => simp [rounds]
  | succ n ih => rw [Nat.mul_succ, rounds_add, ih, h]

theorem common_return_prefix_isometry (first last : List Phase) (n : Nat) (xs ys : List Bool)
    (hw : xs.length = ys.length)
    (hx : rounds (first ++ last) (n + 1) xs = xs)
    (hy : rounds (first ++ last) (n + 1) ys = ys) :
    distance (run first xs) (run first ys) = distance xs ys := by
  apply Nat.le_antisymm (run_nonexpanding first xs ys hw)
  have hs : (run first xs).length = (run first ys).length := by simpa [run_length] using hw
  have ht : (run last (run first xs)).length = (run last (run first ys)).length := by
    simpa [run_length] using hs
  have hr := rounds_nonexpanding (first ++ last) n (run last (run first xs))
    (run last (run first ys)) ht
  rw [rounds, run_append] at hx hy
  rw [hx, hy] at hr
  exact Nat.le_trans hr (run_nonexpanding last (run first xs) (run first ys) hs)

theorem recurrent_prefix_isometry (first last : List Phase) (m n : Nat) (xs ys : List Bool)
    (hw : xs.length = ys.length)
    (hx : rounds (first ++ last) (m + 1) xs = xs)
    (hy : rounds (first ++ last) (n + 1) ys = ys) :
    distance (run first xs) (run first ys) = distance xs ys := by
  have hx' := rounds_mul_of_fixed (first ++ last) (m + 1) (n + 1) xs hx
  have hy' := rounds_mul_of_fixed (first ++ last) (n + 1) (m + 1) ys hy
  rw [Nat.mul_comm (n + 1) (m + 1)] at hy'
  cases h : (m + 1) * (n + 1) with
  | zero =>
    have hp : 0 < (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    rw [h] at hp
    exact (Nat.lt_irrefl 0 hp).elim
  | succ k =>
    rw [h] at hx' hy'
    exact common_return_prefix_isometry first last k xs ys hw hx' hy'

theorem recurrent_phase_step_isometry (first last : List Phase) (phase : Phase) (m n : Nat)
    (xs ys : List Bool) (hw : xs.length = ys.length)
    (hx : rounds (first ++ phase :: last) (m + 1) xs = xs)
    (hy : rounds (first ++ phase :: last) (n + 1) ys = ys) :
    distance (step phase (run first xs)) (step phase (run first ys)) =
      distance (run first xs) (run first ys) := by
  have h₁ := recurrent_prefix_isometry first (phase :: last) m n xs ys hw hx hy
  have hx' : rounds ((first ++ [phase]) ++ last) (m + 1) xs = xs := by
    simpa [List.append_assoc] using hx
  have hy' : rounds ((first ++ [phase]) ++ last) (n + 1) ys = ys := by
    simpa [List.append_assoc] using hy
  have h₂ := recurrent_prefix_isometry (first ++ [phase]) last m n xs ys hw hx' hy'
  simpa [run_append, run, h₁] using h₂

def columnLE {ι : Type} (left right : ι → Bool) : Prop :=
  ∀ i, left i = true → right i = true

theorem comparator_columns_comparable {ι : Type} (carry bit : ι → Bool)
    (h : ∀ i j,
      bitDistance (carry i && bit i) (carry j && bit j) +
        bitDistance (carry i || bit i) (carry j || bit j) =
          bitDistance (carry i) (carry j) + bitDistance (bit i) (bit j)) :
    columnLE carry bit ∨ columnLE bit carry := by
  classical
  by_cases hf : columnLE carry bit
  · exact Or.inl hf
  · apply Or.inr
    intro j hj
    rw [columnLE, Classical.not_forall] at hf
    obtain ⟨i, hi⟩ := hf
    rw [Classical.not_imp, Bool.not_eq_true] at hi
    cases he : carry j with
    | true => rfl
    | false =>
      have hd := h i j
      simp [hi.1, hi.2, he, hj, bitDistance] at hd

theorem comparator_preserves_columns {ι : Type} (carry bit : ι → Bool)
    (h : columnLE carry bit ∨ columnLE bit carry) :
    ((fun i => carry i && bit i) = carry ∧ (fun i => carry i || bit i) = bit) ∨
    ((fun i => carry i && bit i) = bit ∧ (fun i => carry i || bit i) = carry) := by
  rcases h with h | h
  · apply Or.inl
    constructor <;> funext i <;> cases hi : carry i
    all_goals first | simp [hi, h i hi] | simp [hi]
  · apply Or.inr
    constructor <;> funext i <;> cases hi : bit i
    all_goals first | simp [hi, h i hi] | simp [hi]

def comparableScan {ι : Type} (carry : ι → Bool) (allowed : List Bool) :
    List (ι → Bool) → Prop
  | [] => True
  | bit :: bits =>
    match allowed with
    | true :: rest =>
      (columnLE carry bit ∨ columnLE bit carry) ∧
        comparableScan (fun i => carry i && bit i) rest bits
    | false :: rest => comparableScan carry rest bits
    | [] => True

theorem comparableScan_of_isometry {ι : Type} (carry : ι → Bool) (allowed : List Bool)
    (bits : List (ι → Bool))
    (h : ∀ i j,
      distance (place (carry i) allowed (bits.map (· i)))
        (place (carry j) allowed (bits.map (· j))) =
        bitDistance (carry i) (carry j) + distance (bits.map (· i)) (bits.map (· j))) :
    comparableScan carry allowed bits := by
  induction bits generalizing carry allowed with
  | nil => simp [comparableScan]
  | cons bit bits ih =>
    cases allowed with
    | nil => trivial
    | cons lab rest =>
      cases lab with
      | false =>
        apply ih carry rest
        intro i j
        have hp := h i j
        simp only [List.map_cons, place, distance] at hp
        omega
      | true =>
        change (_ ∨ _) ∧ comparableScan (fun i => carry i && bit i) rest bits
        have hp (i j : ι) := h i j
        have hw (i j : ι) : (bits.map (· i)).length = (bits.map (· j)).length := by simp
        have ht (i j : ι) := place_nonexpanding (carry i && bit i) (carry j && bit j) rest
            (bits.map (· i)) (bits.map (· j)) (hw i j)
        simp only [List.map_cons, place, distance] at hp
        constructor
        · apply comparator_columns_comparable
          intro i j
          have h' := hp i j
          have ht' := ht i j
          have hc := comparator_nonexpanding (carry i) (bit i) (carry j) (bit j)
          omega
        · apply ih
          intro i j
          have h' := hp i j
          have ht' := ht i j
          have hc := comparator_nonexpanding (carry i) (bit i) (carry j) (bit j)
          omega

theorem recurrent_comparable_scan {ι : Type} (head : ι → Bool) (bits : List (ι → Bool))
    (allowed : List Bool) (last : List Phase)
    (h : ∀ i, ∃ n, rounds (⟨false, allowed⟩ :: last) (n + 1) (head i :: bits.map (· i)) =
      head i :: bits.map (· i)) : comparableScan (fun i => !(head i)) allowed bits := by
  apply comparableScan_of_isometry
  intro i j
  obtain ⟨m, hm⟩ := h i
  obtain ⟨n, hn⟩ := h j
  let xs : List Bool := head i :: bits.map (fun col => col i)
  let ys : List Bool := head j :: bits.map (fun col => col j)
  have hw : xs.length = ys.length := by simp [xs, ys]
  have hx : rounds ([⟨false, allowed⟩] ++ last) (m + 1) xs = xs := by simpa [xs] using hm
  have hy : rounds ([⟨false, allowed⟩] ++ last) (n + 1) ys = ys := by simpa [ys] using hn
  have hp := recurrent_prefix_isometry [⟨false, allowed⟩] last m n xs ys hw hx hy
  simpa [xs, ys, run, step, distance, bitDistance_compl] using hp

end SymmetricMexWindow
