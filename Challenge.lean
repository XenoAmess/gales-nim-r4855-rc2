module

public import Lean.Elab.Tactic.Omega
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# Odd displacements in four-heap Gale’s Nim

After fixing two positive heaps, the unique fourth heap making each triple
losing defines a row. A row whose late edges all have the same odd length
has an orientation given by the parity of its lower endpoints. The first
statement determines the orientation. The second says that a local pattern
of the wrong orientation forces a longer edge across the same cut.
-/

namespace GalesNim

/-- The four heap sizes in coordinate order. -/
structure Position where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

/-- Count one heap when it is nonempty. -/
def live (n : Nat) : Nat := if n = 0 then 0 else 1

/-- Moves are allowed if at least two heaps are nonempty. -/
def active (x : Position) : Prop :=
  2 ≤ live x.a + live x.b + live x.c + live x.d

/-- Total number of tokens. -/
def mass (x : Position) : Nat := x.a + x.b + x.c + x.d

/-- Strictly reduce one heap of an active position. -/
def Move (x y : Position) : Prop :=
  active x ∧
    ((y.a < x.a ∧ y.b = x.b ∧ y.c = x.c ∧ y.d = x.d) ∨
     (y.a = x.a ∧ y.b < x.b ∧ y.c = x.c ∧ y.d = x.d) ∨
     (y.a = x.a ∧ y.b = x.b ∧ y.c < x.c ∧ y.d = x.d) ∨
     (y.a = x.a ∧ y.b = x.b ∧ y.c = x.c ∧ y.d < x.d))

theorem move_decreases_mass {x y : Position} (h : Move x y) : mass y < mass x := by
  rcases h.2 with h | h | h | h <;> rcases h with ⟨h₁, h₂, h₃, h₄⟩ <;>
    unfold mass <;> omega

/-- A position is losing if none of its legal moves go to a losing position. -/
def Losing (x : Position) : Prop := ∀ y, Move x y → ¬ Losing y
termination_by mass x
decreasing_by exact move_decreases_mass ‹Move x y›

/-- Every triple admits a losing completion. -/
theorem completion_exists (a b c : Nat) : ∃ d, Losing ⟨a, b, c, d⟩ := by
  sorry

/-- A selected fourth heap giving a losing position. The value is unique
on each row with two positive fixed heaps. -/
noncomputable def completion (a b c : Nat) : Nat :=
  Classical.choose (completion_exists a b c)

/-- Eventually addresses of parity `p` pair forward by `d`, and all
addresses of the other parity pair backward by `d`. -/
def EventualParityGapOwner1320 (a b d p : Nat) : Prop :=
  ∃ B, ∀ x≥B, completion a b x=if x%2=p then x+d else x-d

/-- Parity of bookings across a mature cut. It is reversed when `b` is
obtained from `a` by toggling the least bit. -/
def sectionReservationParity (a b cut : Nat) : Nat :=
  (cut + if b = a ^^^ 1 then 1 else 0) % 2

/-- An eventual fixed odd displacement has a prescribed orientation. -/
theorem actual_odd_gap_owner_orientation1320 {a b d p : Nat}
    (ha : 0<a) (hab : a<b) (odd : d%2=1) (phase : p≤1)
    (owner : EventualParityGapOwner1320 a b d p) :
    (d/2+p)%2 = if b=a^^^1 then 1 else 0 := by
  sorry

/-- A local odd-gap pattern of the wrong parity forces an edge longer
than the odd gap to cross the same cut. -/
theorem actual_odd_gap_profile_requires_long_crossing1320 {a b d p c : Nat}
    (ha : 0<a) (hab : a<b) (mature : 2≤c) (cap : d≤a+b)
    (odd : d%2=1) (phase : p≤1) (even : c%2=0)
    (reads : ∀ x, c≤x → x<c+d → completion a b x=if x%2=p then x+d else x-d)
    (mismatch : (d/2+p)%2 ≠ sectionReservationParity a b c) :
    ∃ y, c+d≤y ∧ y<c+(a+b) ∧ completion a b y<c := by
  sorry

end GalesNim
