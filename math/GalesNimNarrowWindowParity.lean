module

public import GalesNimSymbolicSixCertificate

@[expose] public section

/-! The physical reservation parity is unchanged after a verified
tail width reduction, since the removed high slots are all false. -/

namespace SymmetricMexWindow

/-- A genuine backwards width bound on the tail of a row allows a
full physical window to be reconstructed by appending false slots. -/
theorem rowWindow_pad_of_tail_width {row : Nat → Nat} {w u cut : Nat}
    (width : w≤u) (tail : ∀ x≥cut, x≤row x+w) :
    rowWindow u row cut = rowWindow w row cut ++ List.replicate (u-w) false := by
  apply List.ext_getElem (by simp [rowWindow,Nat.add_sub_of_le width])
  intro i hi hj
  have count : (rowWindow w row cut).length=w := List.length_ofFn
  by_cases left : i<w
  · rw [List.getElem_append_left (by simpa only [count] using left)]
    simp [rowWindow]
  · rw [List.getElem_append_right (by rw [count]; omega)]
    have far := tail (cut+i) (Nat.le_add_right _ _)
    simp [rowWindow,show ¬row (cut+i)<cut by omega]

end SymmetricMexWindow

namespace GalesNim

open SymmetricMexWindow

/-- The genuine reservation parity survives every accurate terminal
width bound, even on only a cofinal tail of the section. -/
theorem section_narrow_window_parity {a b w c : Nat}
    (ha : 0<a) (order : a<b) (late : 2≤c) (width : w≤a+b)
    (tail : ∀ x≥c, x≤completion a b x+w) :
    (rowWindow w (completion a b) c).count true%2 = sectionReservationParity a b c := by
  have exactParity := section_reservation_parity (a:=a) (b:=b) (cut:=c) ha order late
  rw [rowWindow_pad_of_tail_width width tail] at exactParity
  simpa [List.count_append,List.count_replicate] using exactParity

/-- For first heap two and second heap at least four, the true parity
of the narrowed reservation window is the parity of its cut. -/
theorem first_two_narrow_window_parity {b w c : Nat}
    (big : 4≤b) (late : 2≤c) (width : w≤2+b)
    (tail : ∀ x≥c, x≤completion 2 b x+w) :
    (rowWindow w (completion 2 b) c).count true%2 = c%2 := by
  have real := section_narrow_window_parity (by decide : 0<2) (by omega : 2<b) late width tail
  have unequal : b≠3 := by omega
  simpa [sectionReservationParity,show (2:Nat)^^^1=3 from rfl,unequal] using real

#print axioms SymmetricMexWindow.rowWindow_pad_of_tail_width
#print axioms section_narrow_window_parity
#print axioms first_two_narrow_window_parity

end GalesNim
