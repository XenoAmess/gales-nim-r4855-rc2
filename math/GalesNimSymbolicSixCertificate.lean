module

public import GalesNimParity

@[expose] public section

/-! The natural reservation parity read from the structural parity proof. -/

namespace GalesNim

open SymmetricMexWindow

def sectionReservationParity (a b cut : Nat) : Nat :=
  (cut + if b = a ^^^ 1 then 1 else 0) % 2

theorem section_reservation_parity {a b cut : Nat} (ha : 0 < a) (order : a < b) (late : 2 ≤ cut) :
    (rowWindow (a + b) (completion a b) cut).count true % 2 =
      sectionReservationParity a b cut := by
  have parity := section_window_parity ha order late
  have casts : ((rowWindow (a + b) (completion a b) cut).count true : ZMod 2) =
      ((cut + if b = a ^^^ 1 then 1 else 0 : Nat) : ZMod 2) := by
    simpa [windowParity, Nat.cast_add, apply_ite] using parity
  exact (ZMod.natCast_eq_natCast_iff _ _ 2).mp casts

end GalesNim
