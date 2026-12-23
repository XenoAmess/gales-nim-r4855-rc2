module

public import SymmetricMexWindow

@[expose] public section

/-!
# Signed permutations of the varying columns

Columns are Boolean functions on a family of recurrent windows. A signed
permutation acts on their ordered list by adjacent swaps and Boolean flips.
The proof keeps every occurrence of a column, including duplicates.
-/

namespace SymmetricMexWindow

abbrev Column (ι : Type) := ι → Bool

def columnCompl {ι : Type} (f : Column ι) : Column ι := fun i => !(f i)

def constantColumn {ι : Type} (f : Column ι) : Prop := ∀ i j, f i = f j

theorem constantColumn_compl {ι : Type} (f : Column ι) :
    constantColumn (columnCompl f) ↔ constantColumn f := by
  constructor
  · intro h i j
    have hh := h i j
    cases hi : f i <;> cases hj : f j <;> simp_all [columnCompl]
  · intro h i j
    simp [columnCompl, h i j]

noncomputable section

open Classical in
def varyingColumns {ι : Type} : List (Column ι) → List (Column ι)
  | [] => []
  | f :: fs => if constantColumn f then varyingColumns fs else f :: varyingColumns fs

inductive SignedPerm {ι : Type} : List (Column ι) → List (Column ι) → Prop where
  | nil : SignedPerm [] []
  | cons (f) {xs ys} : SignedPerm xs ys → SignedPerm (f :: xs) (f :: ys)
  | swap (f g fs) : SignedPerm (g :: f :: fs) (f :: g :: fs)
  | flip (f fs) : SignedPerm (columnCompl f :: fs) (f :: fs)
  | trans {xs ys zs} : SignedPerm xs ys → SignedPerm ys zs → SignedPerm xs zs

theorem SignedPerm.refl {ι : Type} (xs : List (Column ι)) : SignedPerm xs xs := by
  induction xs with
  | nil => exact .nil
  | cons f _ ih => exact .cons f ih

theorem SignedPerm.varying_cons {ι : Type} (f : Column ι) {xs ys : List (Column ι)}
    (h : SignedPerm (varyingColumns xs) (varyingColumns ys)) :
    SignedPerm (varyingColumns (f :: xs)) (varyingColumns (f :: ys)) := by
  classical
  by_cases hf : constantColumn f
  · simpa [varyingColumns, hf] using h
  · simpa [varyingColumns, hf] using SignedPerm.cons f h

theorem SignedPerm.varying_swap {ι : Type} (f g : Column ι) (fs : List (Column ι)) :
    SignedPerm (varyingColumns (g :: f :: fs)) (varyingColumns (f :: g :: fs)) := by
  classical
  by_cases hf : constantColumn f <;> by_cases hg : constantColumn g <;>
    simp [varyingColumns, hf, hg]
  · exact SignedPerm.refl _
  · exact SignedPerm.refl _
  · exact SignedPerm.refl _
  · exact SignedPerm.swap f g _

theorem SignedPerm.varying_flip {ι : Type} (f : Column ι) (fs : List (Column ι)) :
    SignedPerm (varyingColumns (columnCompl f :: fs)) (varyingColumns (f :: fs)) := by
  classical
  by_cases hf : constantColumn f
  · simpa [varyingColumns, constantColumn_compl, hf] using SignedPerm.refl (varyingColumns fs)
  · simpa [varyingColumns, constantColumn_compl, hf] using SignedPerm.flip f (varyingColumns fs)

def placeColumns {ι : Type} (carry : Column ι) (allowed : List Bool) :
    List (Column ι) → List (Column ι)
  | [] => [carry]
  | q :: qs =>
    match allowed with
    | true :: rest => (fun i => carry i || q i) :: placeColumns (fun i => carry i && q i) rest qs
    | false :: rest => q :: placeColumns carry rest qs
    | [] => q :: placeColumns carry [] qs

theorem placeColumns_eval {ι : Type} (i : ι) (carry : Column ι)
    (allowed : List Bool) (bits : List (Column ι)) :
    (placeColumns carry allowed bits).map (· i) = place (carry i) allowed (bits.map (· i)) := by
  induction bits generalizing carry allowed with
  | nil => simp [placeColumns, place]
  | cons q qs ih =>
    cases allowed with
    | nil => simp [placeColumns, place, ih]
    | cons a rest => cases a <;> simp [placeColumns, place, ih]

theorem placeColumns_signedPerm {ι : Type} (carry : Column ι) (allowed : List Bool)
    (bits : List (Column ι)) (h : comparableScan carry allowed bits) :
    SignedPerm (varyingColumns (placeColumns carry allowed bits)) (varyingColumns (carry :: bits)) := by
  induction bits generalizing carry allowed with
  | nil => exact SignedPerm.refl _
  | cons q qs ih =>
    cases allowed with
    | nil =>
      have hn : comparableScan carry [] qs := by cases qs <;> simp [comparableScan]
      exact (SignedPerm.varying_cons q (ih carry [] hn)).trans (SignedPerm.varying_swap carry q qs)
    | cons a rest =>
      cases a with
      | false =>
        exact (SignedPerm.varying_cons q (ih carry rest h)).trans (SignedPerm.varying_swap carry q qs)
      | true =>
        change (columnLE carry q ∨ columnLE q carry) ∧
          comparableScan (fun i => carry i && q i) rest qs at h
        have hp := SignedPerm.varying_cons (fun i => carry i || q i) (ih _ rest h.2)
        rcases comparator_preserves_columns carry q h.1 with ⟨hand, hor⟩ | ⟨hand, hor⟩
        · simp only [placeColumns, hand, hor]
          rw [hand, hor] at hp
          exact hp.trans (SignedPerm.varying_swap carry q qs)
        · simp only [placeColumns, hand, hor]
          rw [hand, hor] at hp
          exact hp

def stepColumns {ι : Type} (phase : Phase) : List (Column ι) → List (Column ι)
  | [] => []
  | q :: qs =>
    if phase.selfAllowed then qs ++ [fun _ => false] else placeColumns (columnCompl q) phase.allowed qs

theorem stepColumns_eval {ι : Type} (i : ι) (phase : Phase) (bits : List (Column ι)) :
    (stepColumns phase bits).map (· i) = step phase (bits.map (· i)) := by
  cases bits with
  | nil => rfl
  | cons q qs =>
    cases hs : phase.selfAllowed <;>
      simp [stepColumns, step, hs, columnCompl, placeColumns_eval, place_without_carry]

theorem varyingColumns_append_const {ι : Type} (q : Column ι) (bits : List (Column ι))
    (h : constantColumn q) : varyingColumns (bits ++ [q]) = varyingColumns bits := by
  classical
  induction bits with
  | nil => simp [varyingColumns, h]
  | cons f fs ih => simp [varyingColumns, ih]

theorem distance_append_false (xs ys : List Bool) (hw : xs.length = ys.length) :
    distance (xs ++ [false]) (ys ++ [false]) = distance xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => decide
    | cons y ys => simp at hw
  | cons x xs ih =>
    cases ys with
    | nil => simp at hw
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using hw
      simp [distance, ih ys ht]

theorem stepColumns_signedPerm {ι : Type} (phase : Phase) (bits : List (Column ι))
    (h : ∀ i j,
      distance ((stepColumns phase bits).map (· i)) ((stepColumns phase bits).map (· j)) =
        distance (bits.map (· i)) (bits.map (· j))) :
    SignedPerm (varyingColumns (stepColumns phase bits)) (varyingColumns bits) := by
  classical
  cases bits with
  | nil => exact SignedPerm.refl _
  | cons q qs =>
    cases hs : phase.selfAllowed with
    | false =>
      have hscan : comparableScan (columnCompl q) phase.allowed qs := by
        apply comparableScan_of_isometry
        intro i j
        have hp := h i j
        simpa [stepColumns, hs, placeColumns_eval, distance, columnCompl, bitDistance_compl] using hp
      simp only [stepColumns, hs, ↓reduceIte]
      exact (placeColumns_signedPerm _ _ _ hscan).trans (SignedPerm.varying_flip q qs)
    | true =>
      have hconstant : constantColumn q := by
        intro i j
        have hw : (qs.map (· i)).length = (qs.map (· j)).length := by simp
        have hp := h i j
        simp only [stepColumns, hs, ↓reduceIte, List.map_append, List.map_cons, List.map_nil,
          distance_append_false _ _ hw, distance] at hp
        by_cases he : q i = q j
        · exact he
        · simp [bitDistance, he] at hp
      have hfalse : constantColumn (fun _ : ι => false) := by intro i j; rfl
      simp [stepColumns, hs, varyingColumns_append_const _ _ hfalse, varyingColumns, hconstant]
      exact SignedPerm.refl _

def runColumns {ι : Type} : List Phase → List (Column ι) → List (Column ι)
  | [], bits => bits
  | phase :: phases, bits => runColumns phases (stepColumns phase bits)

theorem runColumns_eval {ι : Type} (i : ι) (phases : List Phase) (bits : List (Column ι)) :
    (runColumns phases bits).map (· i) = run phases (bits.map (· i)) := by
  induction phases generalizing bits with
  | nil => rfl
  | cons phase phases ih => simp [runColumns, run, ih, stepColumns_eval]

theorem runColumns_signedPerm_of_isometry {ι : Type} (phases : List Phase) (bits : List (Column ι))
    (h : ∀ i j,
      distance ((runColumns phases bits).map (· i)) ((runColumns phases bits).map (· j)) =
        distance (bits.map (· i)) (bits.map (· j))) :
    SignedPerm (varyingColumns (runColumns phases bits)) (varyingColumns bits) := by
  induction phases generalizing bits with
  | nil => exact SignedPerm.refl _
  | cons phase phases ih =>
    have hp (i j : ι) := h i j
    simp only [runColumns] at hp
    have hfirst (i j : ι) :
        distance ((stepColumns phase bits).map (· i)) ((stepColumns phase bits).map (· j)) ≤
          distance (bits.map (· i)) (bits.map (· j)) := by
      rw [stepColumns_eval, stepColumns_eval]
      apply step_nonexpanding
      simp
    have hlast (i j : ι) :
        distance ((runColumns phases (stepColumns phase bits)).map (· i))
          ((runColumns phases (stepColumns phase bits)).map (· j)) ≤
            distance ((stepColumns phase bits).map (· i)) ((stepColumns phase bits).map (· j)) := by
      rw [runColumns_eval, runColumns_eval]
      apply run_nonexpanding
      simp
    have hstep (i j : ι) := Nat.le_antisymm (hfirst i j) ((hp i j) ▸ hlast i j)
    have hrun (i j : ι) := Nat.le_antisymm (hlast i j) ((hp i j).symm ▸ hfirst i j)
    exact (ih _ hrun).trans (stepColumns_signedPerm _ _ hstep)

theorem recurrent_signedPerm {ι : Type} (phases : List Phase) (bits : List (Column ι))
    (h : ∀ i, ∃ n, rounds phases (n + 1) (bits.map (· i)) = bits.map (· i)) :
    SignedPerm (varyingColumns (runColumns phases bits)) (varyingColumns bits) := by
  apply runColumns_signedPerm_of_isometry
  intro i j
  rw [runColumns_eval, runColumns_eval]
  obtain ⟨m, hm⟩ := h i
  obtain ⟨n, hn⟩ := h j
  let xs : List Bool := bits.map (· i)
  let ys : List Bool := bits.map (· j)
  have hw : xs.length = ys.length := by simp [xs, ys]
  have hx : rounds (phases ++ []) (m + 1) xs = xs := by simpa [xs] using hm
  have hy : rounds (phases ++ []) (n + 1) ys = ys := by simpa [ys] using hn
  exact recurrent_prefix_isometry phases [] m n xs ys hw hx hy

end

end SymmetricMexWindow
