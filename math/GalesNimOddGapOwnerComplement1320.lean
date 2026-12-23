module

public import GalesNimNarrowWindowParity

@[expose] public section

namespace GalesNim

open SymmetricMexWindow

/-- A late fixed-gap owner with one chosen parity pointing forward. -/
def EventualParityGapOwner1320 (a b d parity : Nat) : Prop :=
  ∃ B, ∀ x≥B, completion a b x=if x%2=parity then x+d else x-d

private theorem parity_gap_cap1320 {a b d p : Nat} (ha : 0<a) (hab : a<b) (hp : p≤1)
    (owner : EventualParityGapOwner1320 a b d p) : d≤a+b := by
  obtain ⟨B,read⟩ := owner
  let x := 2*B+p
  have aligned : x%2=p := by dsimp [x]; omega
  have bound := (section_bounded ha (ha.trans hab) x).1
  rw [read x (by dsimp [x]; omega),if_pos aligned] at bound
  omega

private theorem read_parity_gap_window1320 {a b d p c : Nat}
    (mature : 0<c)
    (reads : ∀ x, c≤x → x<c+d → completion a b x=if x%2=p then x+d else x-d) :
    rowWindow d (completion a b) c=List.ofFn (fun j : Fin d => decide ((c+j.val)%2≠p)) := by
  unfold rowWindow
  apply List.ofFn_inj.mpr
  funext j
  have close := j.isLt
  rw [reads (c+j.val) (by omega) (by omega)]
  split <;> simp_all <;> omega

private def alternatingLandingBits1320 (w c p : Nat) : List Bool :=
  List.ofFn fun j : Fin w => decide ((c+j.val)%2≠p)

private theorem alternating_landing_pair1320 (w c p : Nat) :
    alternatingLandingBits1320 (w+2) c p =
      decide (c%2≠p) :: decide ((c+1)%2≠p) :: alternatingLandingBits1320 w (c+2) p := by
  unfold alternatingLandingBits1320
  rw [List.ofFn_succ,List.ofFn_succ]
  simp only [Fin.val_zero,Fin.val_succ,Nat.add_zero, List.cons.injEq]
  refine ⟨rfl,rfl,?_⟩
  apply List.ofFn_inj.mpr
  funext j
  simp only [show c+(j.val+1+1)=c+2+j.val by omega]

private theorem alternating_landing_count1320 (n c p : Nat) (even : c%2=0) (phase : p≤1) :
    (alternatingLandingBits1320 (2*n+1) c p).count true=n+p := by
  induction n generalizing c with
  | zero =>
    have pzero : p=0 ∨ p=1 := by omega
    rcases pzero with rfl|rfl <;> simp [alternatingLandingBits1320,even,List.ofFn_succ]
  | succ n ih =>
    have next : (c+2)%2=0 := by omega
    have odd : (c+1)%2=1 := by omega
    have pzero : p=0 ∨ p=1 := by omega
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,alternating_landing_pair1320]
    rcases pzero with rfl|rfl <;> simp [List.count_cons,even,odd,ih _ next]

/-- A genuine fixed odd-gap owner's orientation is determined by half
the gap and the exceptional XOR-neighbour identity. -/
theorem actual_odd_gap_owner_orientation1320 {a b d p : Nat}
    (ha : 0<a) (hab : a<b) (odd : d%2=1) (phase : p≤1)
    (owner : EventualParityGapOwner1320 a b d p) :
    (d/2+p)%2 = if b=a^^^1 then 1 else 0 := by
  have cap := parity_gap_cap1320 ha hab phase owner
  obtain ⟨B,reads⟩ := owner
  let c := 2*(B+1)
  have even : c%2=0 := by dsimp [c]; omega
  have count := section_narrow_window_parity (c:=c) ha hab (by dsimp [c]; omega) cap (fun x late => by
    rw [reads x (by dsimp [c] at late; omega)]
    split <;> omega)
  have word := read_parity_gap_window1320 (c:=c) (by dsimp [c]; omega)
    (fun x late _ => reads x (by dsimp [c] at late; omega))
  change rowWindow d (completion a b) c=alternatingLandingBits1320 d c p at word
  have len : d=2*(d/2)+1 := by omega
  rw [word,show alternatingLandingBits1320 d c p=alternatingLandingBits1320 (2*(d/2)+1) c p from
    congrArg (fun k => alternatingLandingBits1320 k c p) len,
    alternating_landing_count1320 _ _ _ even phase] at count
  by_cases special : b=a^^^1 <;>
    simpa [sectionReservationParity,special,Nat.add_mod,even] using count

/-- Opposite fixed-gap orientations force opposite natural parities
when the gap is odd. The owners can be in distinct rows or columns. -/
theorem actual_odd_gap_twins_force_opposite_parity1320 {a b u v d : Nat}
    (ha : 0<a) (hab : a<b) (hu : 0<u) (huv : u<v) (odd : d%2=1)
    (evenOwner : EventualParityGapOwner1320 a b d 0)
    (oddOwner : EventualParityGapOwner1320 u v d 1) :
    (b=a^^^1) ↔ v≠u^^^1 := by
  have lp := actual_odd_gap_owner_orientation1320 ha hab odd (p:=0) (by decide) evenOwner
  have rp := actual_odd_gap_owner_orientation1320 hu huv odd (p:=1) (by decide) oddOwner
  by_cases s : b=a^^^1 <;> by_cases t : v=u^^^1 <;> simp [s,t] at lp rp ⊢ <;> omega

/-- A nonspecial horizontal bank cannot simultaneously contain both
complementary owners of any fixed odd gap, regardless of their order. -/
theorem actual_nonspecial_odd_gap_twins_impossible1320 {a b v d : Nat}
    (ha : 0<a) (hb : a<b) (hv : a<v) (odd : d%2=1)
    (nonSpecialLeft : b≠a^^^1) (nonSpecialRight : v≠a^^^1)
    (evenOwner : EventualParityGapOwner1320 a b d 0)
    (oddOwner : EventualParityGapOwner1320 a v d 1) : False :=
  nonSpecialLeft ((actual_odd_gap_twins_force_opposite_parity1320 ha hb ha hv odd evenOwner oddOwner).mpr
    nonSpecialRight)

/-- An otherwise forbidden local odd-gap profile can survive only if
a genuinely longer edge crosses the same cut. -/
theorem actual_odd_gap_profile_requires_long_crossing1320 {a b d p c : Nat}
    (ha : 0<a) (hab : a<b) (mature : 2≤c) (cap : d≤a+b)
    (odd : d%2=1) (phase : p≤1) (even : c%2=0)
    (reads : ∀ x, c≤x → x<c+d → completion a b x=if x%2=p then x+d else x-d)
    (mismatch : (d/2+p)%2 ≠ sectionReservationParity a b c) :
    ∃ y, c+d≤y ∧ y<c+(a+b) ∧ completion a b y<c := by
  let upper := List.ofFn (fun j : Fin (a+b-d) => decide (completion a b (c+(d+j.val))<c))
  have full : rowWindow (a+b) (completion a b) c =
      rowWindow d (completion a b) c ++ upper := by
    unfold rowWindow
    rw [show a+b=d+(a+b-d) by omega, List.ofFn_add]
    rfl
  have word := read_parity_gap_window1320 (by omega : 0<c) reads
  change rowWindow d (completion a b) c=alternatingLandingBits1320 d c p at word
  have lowerCount : (rowWindow d (completion a b) c).count true=d/2+p := by
    rw [word,show alternatingLandingBits1320 d c p=alternatingLandingBits1320 (2*(d/2)+1) c p from
      congrArg (fun k => alternatingLandingBits1320 k c p) (by omega)]
    exact alternating_landing_count1320 _ _ _ even phase
  have parity := section_reservation_parity ha hab mature
  rw [full,List.count_append,lowerCount] at parity
  have positive : 0<upper.count true := by
    by_contra! zero
    rw [show upper.count true=0 by omega,Nat.add_zero] at parity
    exact mismatch parity
  obtain ⟨j,found⟩ := List.mem_ofFn.mp (List.count_pos_iff.mp positive)
  have fits := j.isLt
  have arrives := of_decide_eq_true found
  exact ⟨c+(d+j.val),by omega,by omega,arrives⟩

#print axioms actual_odd_gap_owner_orientation1320
#print axioms actual_odd_gap_twins_force_opposite_parity1320
#print axioms actual_nonspecial_odd_gap_twins_impossible1320
#print axioms actual_odd_gap_profile_requires_long_crossing1320

end GalesNim
