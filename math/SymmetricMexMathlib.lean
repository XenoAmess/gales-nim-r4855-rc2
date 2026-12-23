module

public import SymmetricMexSigned
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Tactic.Abel

@[expose] public section

namespace SymmetricMexWindow

/-- Regard a window of length `n` as a vector indexed by `Fin n`. -/
def windowVector {n : Nat} (xs : List Bool) (h : xs.length = n) (i : Fin n) : Bool :=
  xs.get (Fin.cast h.symm i)

private theorem windowVector_cons {n : Nat} (x : Bool) (xs : List Bool) (h : xs.length = n) :
    windowVector (x :: xs) (congrArg Nat.succ h) = Fin.cons x (windowVector xs h) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [windowVector]
  · simp [windowVector]

private theorem hammingDist_cons {n : Nat} (x y : Bool) (xs ys : Fin n → Bool) :
    hammingDist (ι := Fin (n + 1)) (β := fun _ => Bool) (Fin.cons x xs) (Fin.cons y ys) =
      bitDistance x y + hammingDist xs ys := by
  simp only [hammingDist, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases h : x = y <;> simp [bitDistance, h]

theorem distance_eq_hammingDist {n : Nat} (xs ys : List Bool)
    (hx : xs.length = n) (hy : ys.length = n) :
    distance xs ys = hammingDist (windowVector xs hx) (windowVector ys hy) := by
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [distance, hammingDist]
      | cons y ys => simp at hy
    | cons x xs => simp at hx
  | succ n ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        have hxs : xs.length = n := Nat.succ.inj hx
        have hys : ys.length = n := Nat.succ.inj hy
        rw [distance, windowVector_cons x xs hxs, windowVector_cons y ys hys, hammingDist_cons,
          ih xs ys hxs hys]

theorem hammingDist_step_nonexpanding {n : Nat} (phase : Phase) (xs ys : List Bool)
    (hx : xs.length = n) (hy : ys.length = n) :
    hammingDist (windowVector (step phase xs) ((step_length phase xs).trans hx))
      (windowVector (step phase ys) ((step_length phase ys).trans hy)) ≤
        hammingDist (windowVector xs hx) (windowVector ys hy) := by
  rw [← distance_eq_hammingDist, ← distance_eq_hammingDist]
  exact step_nonexpanding phase xs ys (hx.trans hy.symm)

/-- A prescribed set of coordinate flips preserves Hamming distance. -/
theorem hammingDist_flipAt {n : Nat} (flip xs ys : Fin n → Bool) :
    hammingDist (fun i => if flip i then !(xs i) else xs i)
      (fun i => if flip i then !(ys i) else ys i) = hammingDist xs ys := by
  apply hammingDist_comp (fun i b => if flip i then !b else b)
  intro i a b h
  cases hf : flip i
  · simpa [hf] using h
  · have hn : !a = !b := by simpa [hf] using h
    simpa using congrArg Bool.not hn

theorem distance_complement {n : Nat} (xs ys : List Bool) (hx : xs.length = n) (hy : ys.length = n) :
    distance (xs.map Bool.not) (ys.map Bool.not) = distance xs ys := by
  have hmap (zs : List Bool) (hz : zs.length = n) (hz' : (zs.map Bool.not).length = n) :
      windowVector (zs.map Bool.not) hz' = fun i => !(windowVector zs hz i) := by
    funext i
    simp [windowVector, List.get_eq_getElem]
  have hx' : (xs.map Bool.not).length = n := by simpa using hx
  have hy' : (ys.map Bool.not).length = n := by simpa using hy
  rw [distance_eq_hammingDist _ _ hx' hy', distance_eq_hammingDist _ _ hx hy]
  rw [hmap xs hx hx', hmap ys hy hy']
  simpa only [if_true] using
    hammingDist_flipAt (fun _ => true) (windowVector xs hx) (windowVector ys hy)

/-- Shift a periodic tail of the displacement sequence one position forward. -/
def tailShift {α : Type*} (s : Nat → α) : Nat → α := fun i => s (i + 1)

theorem tailShift_iterate_apply {α : Type*} (s : Nat → α) (n i : Nat) :
    (tailShift^[n]) s i = s (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', tailShift, ih, Nat.add_right_comm, Nat.add_assoc]

theorem isPeriodicPt_tailShift_iff {α : Type*} (s : Nat → α) (n : Nat) :
    Function.IsPeriodicPt tailShift n s ↔ Function.Periodic s n := by
  change (tailShift^[n]) s = s ↔ ∀ i, s (i + n) = s i
  simp [funext_iff, tailShift_iterate_apply]

/-- Bit `j` is set when the mate of `cut + j` lies strictly before `cut`. -/
def displacementWindow (width : Nat) (displacement : Nat → Int) (cut : Nat) : List Bool :=
  List.ofFn fun j : Fin width => decide (displacement (cut + j.val) < -(j.val : Int))

theorem displacementWindow_periodic {width cut n : Nat} {s : Nat → Int}
    (h : Function.Periodic s n) :
    displacementWindow width s (cut + n) = displacementWindow width s cut := by
  unfold displacementWindow
  congr 1
  funext j
  rw [Nat.add_right_comm cut n j.val, h (cut + j.val)]

/-- Compare the least alignment return of the windows with the least additive
period of the displacement tail. The scan hypothesis is one complete forcing
schedule between samples. The replay hypothesis says equal sampled windows
determine equal output after old endpoints have left the window. -/
theorem return_period_of_displacement (schedule : List Phase) (width : Nat) (s : Nat → Int)
    (hperiod : s ∈ Function.periodicPts tailShift)
    (hscan : ∀ n,
      run schedule (displacementWindow width s (schedule.length * n)) =
        displacementWindow width s (schedule.length * (n + 1)))
    (hreplay : ∀ n,
      displacementWindow width s (schedule.length * n) = displacementWindow width s 0 →
        ∀ i, s ((i + width) + schedule.length * n) = s (i + width)) :
    Function.minimalPeriod (run schedule) (displacementWindow width s 0) =
      Function.minimalPeriod tailShift s / (Function.minimalPeriod tailShift s).gcd schedule.length := by
  have hsample (n : Nat) : ((run schedule)^[n]) (displacementWindow width s 0) =
      displacementWindow width s (schedule.length * n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, hscan]
  rw [← Function.minimalPeriod_iterate_eq_div_gcd' (n := schedule.length) hperiod]
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change ((run schedule)^[n]) (displacementWindow width s 0) = displacementWindow width s 0 ↔
    ((tailShift^[schedule.length])^[n]) s = s
  rw [hsample, ← Function.iterate_mul]
  change _ ↔ Function.IsPeriodicPt tailShift (schedule.length * n) s
  constructor
  · intro hw
    apply Function.isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate hperiod (n := width)
    apply (isPeriodicPt_tailShift_iff _ _).mpr
    intro i
    simpa only [tailShift_iterate_apply, Nat.add_right_comm i (schedule.length * n) width] using
      hreplay n hw i
  · intro hs
    simpa only [Nat.zero_add] using displacementWindow_periodic (cut := 0)
      ((isPeriodicPt_tailShift_iff _ _).mp hs)

/-- Inside a matching tail, a mate still in the tail points back to its source.
A mate of one of the first `width` vertices may lie before the tail. -/
structure BoundedMatchingTail (width : Nat) (s : Nat → Int) : Prop where
  bounded (i : Nat) : -(width : Int) ≤ s i ∧ s i ≤ width
  mate (i j : Nat) : (i : Int) + s i = j → s j = -s i

theorem BoundedMatchingTail.shift {width : Nat} {s : Nat → Int}
    (h : BoundedMatchingTail width s) (k : Nat) :
    BoundedMatchingTail width (fun i => s (i + k)) := by
  constructor
  · intro i
    exact h.bounded (i + k)
  · intro i j hj
    exact h.mate (i + k) (j + k) (by push_cast; omega)

private theorem positiveDisplacements_eq {width : Nat} {s t : Nat → Int}
    (hs : BoundedMatchingTail width s) (ht : BoundedMatchingTail width t)
    (hw : ∀ c, displacementWindow width s c = displacementWindow width t c)
    (c : Nat) (hc : 0 < s c) : s c = t c := by
  let d := (s c).toNat
  have hd : (d : Int) = s c := Int.toNat_of_nonneg hc.le
  have hbound := (hs.bounded c).2
  have hbit (i j : Nat) (hj : j < width) :
      (s (i + j) < -(j : Int)) ↔ (t (i + j) < -(j : Int)) := by
    exact decide_eq_decide.mp (congrFun (List.ofFn_inj.mp (hw i)) ⟨j, hj⟩)
  have hnext := hbit (c + 1) (d - 1) (by omega)
  rw [show c + 1 + (d - 1) = c + d by omega,
    show -((d - 1 : Nat) : Int) = -(d : Int) + 1 by omega] at hnext
  have hprevious : (s (c + d) < -(d : Int)) ↔ (t (c + d) < -(d : Int)) := by
    by_cases h : d < width
    · exact hbit c d h
    · have hs' := (hs.bounded (c + d)).1
      have ht' := (ht.bounded (c + d)).1
      omega
  have hs' := hs.mate c (c + d) (by push_cast; omega)
  have hval : t (c + d) = -(d : Int) := by omega
  have ht' := ht.mate (c + d) c (by push_cast; omega)
  omega

private theorem nonzeroDisplacements_eq {width : Nat} {s t : Nat → Int}
    (hs : BoundedMatchingTail width s) (ht : BoundedMatchingTail width t)
    (hw : ∀ c, displacementWindow width s c = displacementWindow width t c)
    (c : Nat) (hcut : width ≤ c) (hc : s c ≠ 0) : s c = t c := by
  by_cases hp : 0 < s c
  · exact positiveDisplacements_eq hs ht hw c hp
  · let i := ((c : Int) + s c).toNat
    have hb := (hs.bounded c).1
    have hi : (i : Int) = (c : Int) + s c := Int.toNat_of_nonneg (by omega)
    have hsi := hs.mate c i hi.symm
    have hti := positiveDisplacements_eq hs ht hw i (by omega)
    have htc := ht.mate i c (by omega)
    omega

/-- Matchings with the same future cut windows have the same displacements
after one window width. The newly occupied bit identifies each forward mate.
At the always-vacant sentinel, its position is identified by the width bound. -/
theorem displacement_replay_of_equal_windows {width : Nat} {s t : Nat → Int}
    (hs : BoundedMatchingTail width s) (ht : BoundedMatchingTail width t)
    (hw : ∀ c, displacementWindow width s c = displacementWindow width t c)
    (c : Nat) (hcut : width ≤ c) : s c = t c := by
  by_cases hsn : s c = 0
  · by_cases htn : t c = 0
    · exact hsn.trans htn.symm
    · exact (nonzeroDisplacements_eq ht hs (fun n => (hw n).symm) c hcut htn).symm
  · exact nonzeroDisplacements_eq hs ht hw c hcut hsn

/-- In the window model, the least return in units of one forcing period `L`
is the least displacement period divided by its GCD with `L`. -/
theorem return_period_of_bounded_matching (L width : Nat) (phase : Nat → Phase) (s : Nat → Int)
    (hperiod : s ∈ Function.periodicPts tailShift) (hphase : Function.Periodic phase L)
    (hm : BoundedMatchingTail width s)
    (hstep : ∀ c, step (phase c) (displacementWindow width s c) = displacementWindow width s (c + 1)) :
    Function.minimalPeriod (run (List.ofFn fun j : Fin L => phase j.val)) (displacementWindow width s 0) =
      Function.minimalPeriod tailShift s / (Function.minimalPeriod tailShift s).gcd L := by
  have hrun (k c : Nat) :
      run (List.ofFn fun j : Fin k => phase (c + j.val)) (displacementWindow width s c) =
        displacementWindow width s (c + k) := by
    induction k generalizing c with
    | zero => simp [run]
    | succ k ih =>
      simp only [List.ofFn_succ, Fin.val_zero, Nat.add_zero, run, hstep, Fin.val_succ]
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (c + 1)
  let schedule := List.ofFn fun j : Fin L => phase j.val
  have hlength : schedule.length = L := List.length_ofFn
  change Function.minimalPeriod (run schedule) (displacementWindow width s 0) =
    Function.minimalPeriod tailShift s / (Function.minimalPeriod tailShift s).gcd L
  rw [← hlength]
  apply return_period_of_displacement schedule width s hperiod
  · intro n
    rw [hlength, Nat.mul_succ]
    have hclock : Function.Periodic phase (L * n) := by simpa [Nat.mul_comm] using hphase.nat_mul n
    convert hrun L (L * n) using 2
    apply congrArg List.ofFn
    funext j
    simpa [Nat.add_comm] using (hclock j.val).symm
  · intro n hn i
    rw [hlength] at hn ⊢
    have hclock : Function.Periodic phase (L * n) := by simpa [Nat.mul_comm] using hphase.nat_mul n
    have hshift (c : Nat) : displacementWindow width s (c + L * n) = displacementWindow width s c := by
      induction c with
      | zero => simpa only [Nat.zero_add] using hn
      | succ c ih =>
        rw [Nat.add_right_comm c 1 (L * n), ← hstep (c + L * n), ← hstep c, hclock c, ih]
    have heq (c : Nat) :
        displacementWindow width (fun i => s (i + L * n)) c = displacementWindow width s c := by
      simpa only [displacementWindow, Nat.add_right_comm c] using hshift c
    exact displacement_replay_of_equal_windows (hm.shift (L * n)) hm heq (i + width) (by omega)

/-- Lift the coordinate permutation to two copies, one for each Boolean sign. -/
def signedCover {α : Type*} (next : Equiv.Perm α) (flip : α → Bool) : Equiv.Perm (α × Bool) where
  toFun z := (next z.1, z.2 ^^ flip z.1)
  invFun z := (next.symm z.1, z.2 ^^ flip (next.symm z.1))
  left_inv z := by simp [Bool.xor_assoc]
  right_inv z := by simp [Bool.xor_assoc]

/-- Sum modulo two of the flips encountered along a coordinate trajectory. -/
def cycleFlip {α : Type*} (next : α → α) (flip : α → Bool) (i : α) : Nat → Bool
  | 0 => false
  | n + 1 => cycleFlip next flip i n ^^ flip (next^[n] i)

theorem signedCover_iterate_apply {α : Type*} (next : Equiv.Perm α) (flip : α → Bool)
    (i : α) (b : Bool) (n : Nat) :
    (signedCover next flip)^[n] (i, b) = (next^[n] i, b ^^ cycleFlip next flip i n) := by
  induction n with
  | zero => simp [cycleFlip]
  | succ n ih =>
    simp only [Function.iterate_succ_apply', cycleFlip]
    rw [ih]
    simp [signedCover, Bool.xor_assoc]

/-- A coordinate of period `l` has signed period `l` when the total flip is
even, and `2 * l` when it is odd. -/
theorem signedCover_minimalPeriod {α : Type*} (next : Equiv.Perm α) (flip : α → Bool)
    (i : α) (b : Bool) (hi : i ∈ Function.periodicPts next) :
    let l := Function.minimalPeriod next i
    Function.minimalPeriod (signedCover next flip) (i, b) =
      l * (if cycleFlip next flip i l then 2 else 1) := by
  let l := Function.minimalPeriod next i
  let lift : α × Bool → α × Bool := signedCover next flip
  let e := cycleFlip next flip i l
  change Function.minimalPeriod lift (i, b) = l * (if e then 2 else 1)
  have hl : 0 < l := Function.minimalPeriod_pos_of_mem_periodicPts hi
  have hbase : next^[l] i = i := Function.iterate_minimalPeriod
  have honce (bit : Bool) : lift^[l] (i, bit) = (i, bit ^^ e) := by
    change (signedCover next flip)^[l] (i, bit) = _
    rw [signedCover_iterate_apply, hbase]
  have htwo : Function.IsPeriodicPt (lift^[l]) 2 (i, b) := by
    change (lift^[l])^[2] (i, b) = (i, b)
    rw [Function.iterate_succ_apply', Function.iterate_one, honce, honce]
    simp [Bool.xor_assoc]
  have hlift : (i, b) ∈ Function.periodicPts lift := by
    apply Function.mk_mem_periodicPts (Nat.mul_pos hl (by decide : 0 < 2))
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_mul] using htwo
  have hproj : Function.Semiconj Prod.fst lift next := fun _ => rfl
  have hd : l ∣ Function.minimalPeriod lift (i, b) :=
    ((Function.isPeriodicPt_minimalPeriod lift (i, b)).map hproj).minimalPeriod_dvd
  have hiter : Function.minimalPeriod (lift^[l]) (i, b) = (if e then 2 else 1) := by
    cases he : e with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Function.minimalPeriod_eq_one_iff_isFixedPt.mpr
      change lift^[l] (i, b) = (i, b)
      rw [honce, he, Bool.xor_false]
    | true =>
      simp only [↓reduceIte]
      have hle := htwo.minimalPeriod_le (by decide : 0 < 2)
      have hpos := htwo.minimalPeriod_pos (by decide : 0 < 2)
      have hne : Function.minimalPeriod (lift^[l]) (i, b) ≠ 1 := by
        intro h
        have hfix := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h
        change lift^[l] (i, b) = (i, b) at hfix
        rw [honce, he, Bool.xor_true] at hfix
        exact Bool.not_ne_self b (congrArg Prod.snd hfix)
      omega
  have hdiv := Function.minimalPeriod_iterate_eq_div_gcd' (n := l) hlift
  rw [Nat.gcd_eq_right hd] at hdiv
  calc
    Function.minimalPeriod lift (i, b) = l * (Function.minimalPeriod lift (i, b) / l) :=
      (Nat.mul_div_cancel' hd).symm
    _ = _ := by rw [← hdiv, hiter]

/-- Each varying output position uses one distinct input position and one
Boolean flip. This retains the identity of duplicate columns. -/
theorem SignedPerm.realize {ι : Type} {xs ys : List (Column ι)} (h : SignedPerm xs ys) :
    ∃ (e : Fin xs.length ≃ Fin ys.length) (flip : Fin xs.length → Bool),
      ∀ j i, xs.get j i = (ys.get (e j) i ^^ flip j) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, Fin.elim0, fun j => Fin.elim0 j⟩
  | @cons f xs ys h ih =>
    obtain ⟨e, flip, he⟩ := ih
    let e' := (finSuccEquiv xs.length).trans (e.optionCongr.trans (finSuccEquiv ys.length).symm)
    refine ⟨e', Fin.cases false flip, ?_⟩
    intro j i
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [e']
      rfl
    · simpa [e', List.get_cons_succ', Equiv.optionCongr_apply] using he j i
  | swap f g fs =>
    let one : Fin (fs.length + 2) := (0 : Fin (fs.length + 1)).succ
    refine ⟨Equiv.swap (0 : Fin (fs.length + 2)) one, fun _ => false, ?_⟩
    intro j i
    refine Fin.cases ?_ (fun j => ?_) j
    · change (g :: f :: fs).get 0 i = ((f :: g :: fs).get ((Equiv.swap 0 one) 0) i ^^ false)
      rw [Equiv.swap_apply_left, Bool.xor_false]
      rfl
    · refine Fin.cases ?_ (fun j => ?_) j
      · change (g :: f :: fs).get one i = ((f :: g :: fs).get ((Equiv.swap 0 one) one) i ^^ false)
        rw [Equiv.swap_apply_right, Bool.xor_false]
        rfl
      · have hz : j.succ.succ ≠ (0 : Fin (fs.length + 2)) := Fin.succ_ne_zero _
        have ho : j.succ.succ ≠ one := fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h)
        simp [Equiv.swap_apply_of_ne_of_ne hz ho, List.get_cons_succ']
  | flip f fs =>
    refine ⟨Equiv.refl _, Fin.cases true (fun _ => false), ?_⟩
    intro j i
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
      rfl
    · simp [List.get_cons_succ']
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨e₁, flip₁, he₁⟩ := ih₁
    obtain ⟨e₂, flip₂, he₂⟩ := ih₂
    refine ⟨e₁.trans e₂, (fun j => flip₂ (e₁ j) ^^ flip₁ j), ?_⟩
    intro j i
    rw [he₁ j i, he₂ (e₁ j) i, Bool.xor_assoc]
    rfl

private theorem columns_eq_of_rows {ι : Type} {xs ys : List (Column ι)}
    (hlen : xs.length = ys.length) (h : ∀ i, xs.map (· i) = ys.map (· i)) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have htail i := (List.cons.inj (h i)).2
      have hhead : x = y := funext fun i => (List.cons.inj (h i)).1
      rw [hhead, ih (by simpa using hlen) htail]

private theorem constantColumn_comp_equiv {ι : Type} (next : Equiv.Perm ι) (col : Column ι) :
    constantColumn (col ∘ next) ↔ constantColumn col := by
  constructor
  · intro h i j
    simpa [Function.comp] using h (next.symm i) (next.symm j)
  · intro h i j
    exact h (next i) (next j)

private theorem varyingColumns_comp_equiv {ι : Type} (next : Equiv.Perm ι) (cols : List (Column ι)) :
    varyingColumns (cols.map (fun c => c ∘ next)) = (varyingColumns cols).map (fun c => c ∘ next) := by
  classical
  induction cols with
  | nil => simp [varyingColumns]
  | cons c cols ih => by_cases hc : constantColumn c <;>
      simp [varyingColumns, constantColumn_comp_equiv, hc, ih]

/-- A recurrent row family whose advancing map permutes its rows admits a
single coordinate permutation and flip vector valid simultaneously on every row. -/
theorem recurrent_coordinate_action {ι : Type} [Nonempty ι] (schedule : List Phase)
    (cols : List (Column ι)) (rowShift : Equiv.Perm ι)
    (h : ∀ i, run schedule (cols.map (· i)) = cols.map (· (rowShift i)))
    (hrecur : ∀ i, ∃ n, rounds schedule (n + 1) (cols.map (· i)) = cols.map (· i)) :
    let varying := varyingColumns cols
    ∃ (next : Equiv.Perm (Fin varying.length)) (flip : Fin varying.length → Bool),
      ∀ j i, varying.get j (rowShift i) = (varying.get (next j) i ^^ flip j) := by
  let varying := varyingColumns cols
  have hrows (i : ι) : (runColumns schedule cols).map (· i) =
      (cols.map (fun c => c ∘ rowShift)).map (· i) := by
    simpa only [runColumns_eval, List.map_map, Function.comp_def] using h i
  have hlen : (runColumns schedule cols).length = (cols.map (fun c => c ∘ rowShift)).length := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    simpa using congrArg List.length (hrows i)
  have hcols := columns_eq_of_rows hlen hrows
  have hsigned := recurrent_signedPerm schedule cols hrecur
  rw [hcols, varyingColumns_comp_equiv] at hsigned
  obtain ⟨e, f, he⟩ := hsigned.realize
  let castIndex : Fin varying.length ≃ Fin (varying.map (fun c => c ∘ rowShift)).length :=
    finCongr (List.length_map _).symm
  refine ⟨castIndex.trans e, fun j => f (castIndex j), ?_⟩
  intro j i
  simpa [castIndex, Function.comp, List.get_eq_getElem] using he (castIndex j) i

private theorem rows_eq_of_varying_eq {ι : Type} (cols : List (Column ι)) (i j : ι)
    (h : (varyingColumns cols).map (· i) = (varyingColumns cols).map (· j)) :
    cols.map (· i) = cols.map (· j) := by
  classical
  induction cols with
  | nil => rfl
  | cons c cols ih =>
    by_cases hc : constantColumn c
    · simp only [varyingColumns, if_pos hc] at h
      simp [hc i j, ih h]
    · simp only [varyingColumns, if_neg hc, List.map_cons, List.cons.injEq] at h
      simp [h.1, ih h.2]

/-- The return length divides the LCM of the exact signed periods of the
coordinate cycles. Taking one term per coordinate leaves the LCM unchanged. -/
theorem recurrent_period_dvd_signed_lcm {ι : Type} [Nonempty ι] (schedule : List Phase)
    (cols : List (Column ι)) (rowShift : Equiv.Perm ι)
    (h : ∀ i, run schedule (cols.map (· i)) = cols.map (· (rowShift i)))
    (hrecur : ∀ i, ∃ n, rounds schedule (n + 1) (cols.map (· i)) = cols.map (· i)) :
    let varying := varyingColumns cols
    ∃ (next : Equiv.Perm (Fin varying.length)) (flip : Fin varying.length → Bool),
      (∀ j i, varying.get j (rowShift i) = (varying.get (next j) i ^^ flip j)) ∧
      ∀ i,
        Function.minimalPeriod (run schedule) (cols.map (· i)) ∣
          Finset.univ.lcm fun j =>
            let l := Function.minimalPeriod next j
            l * (if cycleFlip next flip j l then 2 else 1) := by
  let varying := varyingColumns cols
  obtain ⟨next, flip, hact⟩ := recurrent_coordinate_action schedule cols rowShift h hrecur
  refine ⟨next, flip, hact, ?_⟩
  let lengthAt (j : Fin varying.length) :=
    let l := Function.minimalPeriod next j
    l * (if cycleFlip next flip j l then 2 else 1)
  let common := Finset.univ.lcm lengthAt
  have hcover (j : Fin varying.length) : (signedCover next flip)^[common] (j, false) = (j, false) := by
    have hj : j ∈ Function.periodicPts next := next.injective.mem_periodicPts j
    have hd : Function.minimalPeriod (signedCover next flip) (j, false) ∣ common := by
      rw [signedCover_minimalPeriod _ _ _ _ hj]
      exact Finset.dvd_lcm (Finset.mem_univ j)
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hd
  have hadvance (n : Nat) (i : ι) :
      (run schedule)^[n] (cols.map (· i)) = cols.map (· (rowShift^[n] i)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, h, Function.iterate_succ_apply']
  have hsign (n : Nat) (j : Fin varying.length) (i : ι) :
      varying.get j (rowShift^[n] i) = (varying.get (next^[n] j) i ^^ cycleFlip next flip j n) := by
    induction n generalizing i with
    | zero => simp [cycleFlip]
    | succ n ih =>
      rw [Function.iterate_succ_apply, ih, hact, Function.iterate_succ_apply', cycleFlip, Bool.xor_assoc,
        Bool.xor_comm (flip (next^[n] j))]
  intro i
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  change (run schedule)^[common] (cols.map (· i)) = cols.map (· i)
  rw [hadvance]
  apply rows_eq_of_varying_eq
  apply List.ext_getElem (by simp)
  intro k hk _
  let j : Fin varying.length := ⟨k, by simpa [varying] using hk⟩
  have he := hcover j
  rw [signedCover_iterate_apply, Bool.false_xor] at he
  have he₁ : next^[common] j = j := congrArg Prod.fst he
  have he₂ : cycleFlip next flip j common = false := congrArg Prod.snd he
  have hw := hsign common j i
  rw [he₁, he₂, Bool.xor_false] at hw
  simpa [varying, j, List.get_eq_getElem] using hw

private def bitParity (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Parity of the number of occupied coordinates in a window. -/
def windowParity (bits : List Bool) : ZMod 2 := (bits.count true : Nat)

private theorem windowParity_cons (x : Bool) (xs : List Bool) :
    windowParity (x :: xs) = bitParity x + windowParity xs := by
  cases x <;> simp [windowParity, bitParity, List.count_cons, add_comm]

private theorem bitParity_compl (x : Bool) : bitParity (!x) = 1 + bitParity x := by
  cases x <;> decide

private theorem bitParity_xor (x y : Bool) : bitParity (x ^^ y) = bitParity x + bitParity y := by
  cases x <;> cases y <;> decide

private theorem place_parity (carry : Bool) (allowed xs : List Bool) :
    windowParity (place carry allowed xs) = bitParity carry + windowParity xs := by
  induction xs generalizing carry allowed with
  | nil =>
    rw [place, windowParity_cons]
  | cons x xs ih =>
    cases allowed with
    | nil => simp only [place, windowParity_cons, ih]; abel
    | cons lab allowed =>
      cases lab with
      | false => simp only [place, windowParity_cons, ih]; abel
      | true =>
        have h : bitParity (carry || x) + bitParity (carry && x) = bitParity carry + bitParity x := by
          cases carry <;> cases x <;> decide
        simp only [place, windowParity_cons, ih, ← add_assoc, h]

private theorem step_parity (phase : Phase) (xs : List Bool) (hphase : phase.selfAllowed = false)
    (hw : 0 < xs.length) : windowParity (step phase xs) = 1 + windowParity xs := by
  cases xs with
  | nil => simp at hw
  | cons x xs => simp [step, hphase, place_parity, windowParity_cons, bitParity_compl, add_assoc]

theorem step_parity_of_head (phase : Phase) (q : Bool) (xs : List Bool) :
    windowParity (step phase (q :: xs)) =
      windowParity (q :: xs) + (if phase.selfAllowed = true ∧ q = false then 0 else 1) := by
  cases h : phase.selfAllowed with
  | false => simpa [h, add_comm] using step_parity phase (q :: xs) h (by simp)
  | true =>
    cases q <;> simp [step, h, place_parity, windowParity_cons, bitParity]
    rw [add_right_comm, show (1 : ZMod 2) + 1 = 0 by decide, zero_add]

private theorem run_parity (schedule : List Phase) (xs : List Bool) (hw : 0 < xs.length)
    (hself : ∀ phase ∈ schedule, phase.selfAllowed = false) :
    windowParity (run schedule xs) = (schedule.length : ZMod 2) + windowParity xs := by
  induction schedule generalizing xs with
  | nil => simp [run]
  | cons phase phases ih =>
    have hwidth : 0 < (step phase xs).length := by simpa only [step_length] using hw
    rw [run, ih _ hwidth (fun p hp => hself p (List.mem_cons_of_mem _ hp)),
      step_parity _ _ (hself phase (List.mem_cons_self ..)) hw]
    simp [Nat.cast_succ, add_assoc]

private theorem constant_parity_difference {ι : Type} (cols : List (Column ι)) (i j : ι) :
    windowParity (cols.map (· i)) - windowParity ((varyingColumns cols).map (· i)) =
      windowParity (cols.map (· j)) - windowParity ((varyingColumns cols).map (· j)) := by
  classical
  induction cols with
  | nil => rfl
  | cons c cols ih =>
    by_cases hc : constantColumn c
    · simp only [List.map_cons, varyingColumns, if_pos hc, windowParity_cons, add_sub_assoc]
      rw [ih, hc i j]
    · simp only [List.map_cons, varyingColumns, if_neg hc, windowParity_cons, add_sub_add_left_eq_sub]
      exact ih

private theorem parity_eq_sum {ι : Type} (cols : List (Column ι)) (i : ι) :
    windowParity (cols.map (· i)) = ∑ j : Fin cols.length, bitParity (cols.get j i) := by
  induction cols with
  | nil => simp [windowParity]
  | cons c cols ih =>
    simp [windowParity_cons, Fin.sum_univ_succ, List.getElem_cons_succ, ih]
    rfl

/-- Under self-forbidden forcing, the XOR of all coordinate flips equals
one for an odd clock and zero for an even clock. -/
theorem coordinate_flip_parity {ι : Type} [Nonempty ι] (schedule : List Phase)
    (cols : List (Column ι)) (rowShift : Equiv.Perm ι)
    (h : ∀ i, run schedule (cols.map (· i)) = cols.map (· (rowShift i)))
    (hw : 0 < cols.length) (hself : ∀ phase ∈ schedule, phase.selfAllowed = false)
    (next : Equiv.Perm (Fin (varyingColumns cols).length))
    (flip : Fin (varyingColumns cols).length → Bool)
    (hact : ∀ j i, (varyingColumns cols).get j (rowShift i) =
      ((varyingColumns cols).get (next j) i ^^ flip j)) :
    (∑ j, (if flip j then 1 else 0 : ZMod 2)) = (schedule.length : ZMod 2) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let before := windowParity ((varyingColumns cols).map (· i))
  let after := windowParity ((varyingColumns cols).map (· (rowShift i)))
  have hwindow := run_parity schedule (cols.map (· i)) (by simpa using hw) hself
  rw [h i] at hwindow
  have hdiff := constant_parity_difference cols (rowShift i) i
  rw [hwindow] at hdiff
  change (schedule.length : ZMod 2) + windowParity (cols.map (· i)) - after =
    windowParity (cols.map (· i)) - before at hdiff
  have hvary : after = before + (schedule.length : ZMod 2) := by
    let whole := windowParity (cols.map (· i))
    calc
      after = (schedule.length : ZMod 2) + whole - ((schedule.length : ZMod 2) + whole - after) := by abel
      _ = (schedule.length : ZMod 2) + whole - (whole - before) := by rw [hdiff]
      _ = before + (schedule.length : ZMod 2) := by abel
  have hsum : after = before + ∑ j, bitParity (flip j) := by
    dsimp [after, before]
    rw [parity_eq_sum, parity_eq_sum]
    simp only [hact, bitParity_xor, Finset.sum_add_distrib]
    rw [Equiv.sum_comp next (fun j => bitParity ((varyingColumns cols).get j i))]
  exact add_left_cancel (hsum.symm.trans hvary)

private theorem rounds_eq_iterate (schedule : List Phase) (n : Nat) (xs : List Bool) :
    rounds schedule n xs = (run schedule)^[n] xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => rw [rounds, Function.iterate_succ_apply, ih]

/-- An odd forcing clock with no self-pairing requires an even window return. -/
theorem even_return_of_odd_clock (schedule : List Phase) (xs : List Bool)
    (hw : 0 < xs.length) (hself : ∀ phase ∈ schedule, phase.selfAllowed = false)
    (hodd : Odd schedule.length) : Even (Function.minimalPeriod (run schedule) xs) := by
  have hp (n : Nat) (row : List Bool) (hw : 0 < row.length) :
      windowParity (rounds schedule n row) = (n : ZMod 2) * schedule.length + windowParity row := by
    induction n generalizing row with
    | zero => simp [rounds]
    | succ n ih =>
      have hwidth : 0 < (run schedule row).length := by simpa only [run_length] using hw
      rw [rounds, ih _ hwidth, run_parity _ _ hw hself, Nat.cast_succ, add_mul, one_mul, add_assoc]
  let p := Function.minimalPeriod (run schedule) xs
  have hfix : (run schedule)^[p] xs = xs := Function.iterate_minimalPeriod
  have hc := hp p xs hw
  rw [rounds_eq_iterate, hfix] at hc
  have hL : (schedule.length : ZMod 2) = 1 := by
    change (schedule.length : ZMod 2) = ((1 : Nat) : ZMod 2)
    exact (ZMod.natCast_eq_natCast_iff schedule.length 1 2).mpr
      (by simpa [Nat.ModEq] using Nat.odd_iff.mp hodd)
  rw [hL, mul_one] at hc
  have hz : (p : ZMod 2) = 0 := add_right_cancel (hc.symm.trans (by simp))
  exact Nat.even_iff.mpr (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff p 2).mp hz))

private theorem apply_iterate_finRotate {α : Type*} (f : α → α) (x : α) {n : Nat}
    (h : Function.IsPeriodicPt f n x) (i : Fin n) : f (f^[i.val] x) = f^[(finRotate n i).val] x := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨k, hk⟩ := i
    rw [← Function.iterate_succ_apply' f k x]
    by_cases hlt : k < n
    · rw [finRotate_of_lt hlt]
    · have heq : k = n := by omega
      subst k
      rw [finRotate_last']
      exact h

/-- The occupancy at every coordinate along the orbit of a single window. -/
def orbitColumns (schedule : List Phase) (xs : List Bool) (m : Nat) : List (Column (Fin m)) :=
  List.ofFn fun j : Fin xs.length => fun i : Fin m =>
    windowVector (rounds schedule i.val xs) (rounds_length schedule i.val xs) j

theorem orbitColumns_eval (schedule : List Phase) (xs : List Bool) (m : Nat) (i : Fin m) :
    (orbitColumns schedule xs m).map (· i) = (run schedule)^[i.val] xs := by
  rw [← rounds_eq_iterate]
  apply List.ext_getElem (by simp [orbitColumns, rounds_length])
  intro k _ _
  simp [orbitColumns, windowVector, List.get_eq_getElem]

/-- The divisibility and flip parity conclusions on the canonical orbit of
an actual recurrent window, with no assumed indexing or permutation of rows. -/
theorem recurrent_window_signed_structure (schedule : List Phase) (xs : List Bool)
    (hperiod : xs ∈ Function.periodicPts (run schedule)) :
    let m := Function.minimalPeriod (run schedule) xs
    let varying := varyingColumns (orbitColumns schedule xs m)
    ∃ (next : Equiv.Perm (Fin varying.length)) (flip : Fin varying.length → Bool),
      (m ∣ Finset.univ.lcm fun j =>
        let l := Function.minimalPeriod next j
        l * (if cycleFlip next flip j l then 2 else 1)) ∧
      (0 < xs.length → (∀ phase ∈ schedule, phase.selfAllowed = false) →
        (∑ j, (if flip j then 1 else 0 : ZMod 2)) = (schedule.length : ZMod 2)) := by
  let m := Function.minimalPeriod (run schedule) xs
  let cols := orbitColumns schedule xs m
  have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hperiod
  have hmk : Function.IsPeriodicPt (run schedule) m xs := Function.isPeriodicPt_minimalPeriod _ _
  let i₀ : Fin m := ⟨0, hm⟩
  haveI : Nonempty (Fin m) := ⟨i₀⟩
  have hstep (i : Fin m) : run schedule (cols.map (· i)) = cols.map (· (finRotate m i)) := by
    simpa [cols, orbitColumns_eval] using apply_iterate_finRotate (run schedule) xs hmk i
  have hcycles (i : Fin m) : ∃ n, rounds schedule (n + 1) (cols.map (· i)) = cols.map (· i) := by
    refine ⟨m - 1, ?_⟩
    rw [Nat.sub_add_cancel (by omega), rounds_eq_iterate]
    simpa [cols, orbitColumns_eval] using (hmk.apply_iterate i.val).eq
  obtain ⟨next, flip, hact, hdvd⟩ := recurrent_period_dvd_signed_lcm schedule cols (finRotate m) hstep hcycles
  refine ⟨next, flip, ?_, ?_⟩
  · simpa [cols, orbitColumns_eval, i₀] using hdvd i₀
  · intro hw hself
    exact coordinate_flip_parity schedule cols (finRotate m) hstep (by simpa [cols, orbitColumns] using hw)
      hself next flip hact

abbrev CoordinateCycle {d : Nat} (next : Equiv.Perm (Fin d)) := Quotient (Equiv.Perm.SameCycle.setoid next)

noncomputable instance {d : Nat} (next : Equiv.Perm (Fin d)) : Fintype (CoordinateCycle next) :=
  Fintype.ofFinite _

noncomputable def coordinateCycleLength {d : Nat} (next : Equiv.Perm (Fin d))
    (q : CoordinateCycle next) : Nat := Function.minimalPeriod next q.out

theorem coord_iterate_sameCycle {d : Nat} (next : Equiv.Perm (Fin d)) (base : Fin d) (k : Nat) :
    next.SameCycle base (next^[k] base) := by
  refine ⟨(k : Int), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow]

noncomputable def coordinateCycleFiber {d : Nat} (next : Equiv.Perm (Fin d)) (q : CoordinateCycle next) :
    Fin (coordinateCycleLength next q) ≃ {i : Fin d // Quotient.mk (Equiv.Perm.SameCycle.setoid next) i = q} := by
  let f (k : Fin (coordinateCycleLength next q)) : { i : Fin d // Quotient.mk (Equiv.Perm.SameCycle.setoid next) i = q } :=
    ⟨next^[k.val] q.out, (Quotient.sound (coord_iterate_sameCycle next q.out k.val).symm).trans (Quotient.out_eq q)⟩
  apply Equiv.ofBijective f
  constructor
  · intro k j h
    apply Fin.ext
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod k.isLt j.isLt).mp (congrArg Subtype.val h)
  · intro y
    have h : next.SameCycle q.out y.val := Quotient.exact ((Quotient.out_eq q).trans y.property.symm)
    obtain ⟨k, hk⟩ := h.exists_pow_eq'
    have hp : 0 < coordinateCycleLength next q :=
      Function.minimalPeriod_pos_of_mem_periodicPts (next.injective.mem_periodicPts q.out)
    refine ⟨⟨k % coordinateCycleLength next q, Nat.mod_lt _ hp⟩, ?_⟩
    apply Subtype.ext
    change next^[k % Function.minimalPeriod next q.out] q.out = y.val
    rw [Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]
    exact hk.2

/-- The disjoint union of one copy of each coordinate cycle is the set of all coordinates. -/
noncomputable def coordinateCycleEnumeration {d : Nat} (next : Equiv.Perm (Fin d)) :
    (Σ q : CoordinateCycle next, Fin (coordinateCycleLength next q)) ≃ Fin d :=
  (Equiv.sigmaCongrRight (coordinateCycleFiber next)).trans
    (Equiv.sigmaFiberEquiv (Quotient.mk (Equiv.Perm.SameCycle.setoid next)))

private theorem cycleFlip_eq_sum {d : Nat} (next : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (j : Fin d) (n : Nat) :
    bitParity (cycleFlip next flip j n) = ∑ k : Fin n, bitParity (flip (next^[k.val] j)) := by
  induction n with
  | zero => simp [cycleFlip, bitParity]
  | succ n ih => simp [cycleFlip, bitParity_xor, ih, Fin.sum_univ_castSucc]

theorem coordinateCycleLength_sum {d : Nat} (next : Equiv.Perm (Fin d)) :
    (∑ q : CoordinateCycle next, coordinateCycleLength next q) = d := by
  have h := Fintype.card_congr (coordinateCycleEnumeration next)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using h

theorem coordinateCycleParity_sum {d : Nat} (next : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    (∑ q : CoordinateCycle next, (if cycleFlip next flip q.out (coordinateCycleLength next q) then 1 else 0 : ZMod 2)) =
      ∑ i, (if flip i then 1 else 0 : ZMod 2) := by
  change (∑ q : CoordinateCycle next, bitParity (cycleFlip next flip q.out (coordinateCycleLength next q))) =
    ∑ i, bitParity (flip i)
  simp_rw [cycleFlip_eq_sum]
  let term (a : Σ q : CoordinateCycle next, Fin (coordinateCycleLength next q)) :=
    bitParity (flip (coordinateCycleEnumeration next a))
  change (∑ q, ∑ k, term ⟨q, k⟩) = _
  rw [← Fintype.sum_sigma term]
  exact Equiv.sum_comp (coordinateCycleEnumeration next) (fun i => bitParity (flip i))

noncomputable def signedCoordinatePeriod {d : Nat} (next : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (i : Fin d) : Nat :=
  let l := Function.minimalPeriod next i
  l * (if cycleFlip next flip i l then 2 else 1)

private theorem signedCoordinatePeriod_iterate {d : Nat} (next : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (i : Fin d) (n : Nat) :
    signedCoordinatePeriod next flip (next^[n] i) = signedCoordinatePeriod next flip i := by
  let cover := signedCover next flip
  have hperiod : (i, false) ∈ Function.periodicPts cover := cover.injective.mem_periodicPts _
  have hp := Function.minimalPeriod_apply_iterate hperiod n
  change Function.minimalPeriod (signedCover next flip) ((signedCover next flip)^[n] (i, false)) =
    Function.minimalPeriod (signedCover next flip) (i, false) at hp
  rw [signedCover_iterate_apply,
    signedCover_minimalPeriod _ _ _ _ (next.injective.mem_periodicPts (next^[n] i)),
    signedCover_minimalPeriod _ _ _ _ (next.injective.mem_periodicPts i)] at hp
  exact hp

/-- Repeating an identical period for every coordinate in its cycle does
not change the LCM. -/
theorem coordinateSignedLCM_eq {d : Nat} (next : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    (Finset.univ.lcm fun i : Fin d => signedCoordinatePeriod next flip i) =
    Finset.univ.lcm fun q : CoordinateCycle next =>
      coordinateCycleLength next q * (if cycleFlip next flip q.out (coordinateCycleLength next q) then 2 else 1) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i _
    let q : CoordinateCycle next := Quotient.mk (Equiv.Perm.SameCycle.setoid next) i
    have he : next.SameCycle q.out i := Quotient.exact (Quotient.out_eq q)
    obtain ⟨k, hk⟩ := he.exists_pow_eq'
    have hi : next^[k] q.out = i := by simpa only [Equiv.Perm.coe_pow] using hk.2
    rw [← hi, signedCoordinatePeriod_iterate]
    exact Finset.dvd_lcm (Finset.mem_univ q)
  · apply Finset.lcm_dvd
    intro q _
    exact Finset.dvd_lcm (Finset.mem_univ q.out)

theorem coordinateCycleLength_pos {d : Nat} (next : Equiv.Perm (Fin d)) (q : CoordinateCycle next) :
    0 < coordinateCycleLength next q :=
  Function.minimalPeriod_pos_of_mem_periodicPts (next.injective.mem_periodicPts q.out)

theorem coordinateCycleParity_count {d : Nat} (next : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    ((Finset.univ.filter fun q : CoordinateCycle next =>
      cycleFlip next flip q.out (coordinateCycleLength next q)).card : ZMod 2) =
      ∑ q : CoordinateCycle next, (if cycleFlip next flip q.out (coordinateCycleLength next q) then 1 else 0 : ZMod 2) := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro q _
  cases h : cycleFlip next flip q.out (coordinateCycleLength next q) <;> simp [h]

/-- Signed-cycle data on a genuine recurrent window. The cycle lengths
partition the varying coordinates; their signed orders give a return period;
under self-forbidden forcing, the number of odd cycles has the clock parity. -/
theorem recurrent_window_cycle_structure (schedule : List Phase) (xs : List Bool)
    (hperiod : xs ∈ Function.periodicPts (run schedule)) :
    let m := Function.minimalPeriod (run schedule) xs
    let d := (varyingColumns (orbitColumns schedule xs m)).length
    ∃ (next : Equiv.Perm (Fin d)) (flip : Fin d → Bool),
      (∀ q : CoordinateCycle next, 0 < coordinateCycleLength next q) ∧
      (∑ q : CoordinateCycle next, coordinateCycleLength next q) = d ∧
      (m ∣ Finset.univ.lcm fun q : CoordinateCycle next =>
        coordinateCycleLength next q * (if cycleFlip next flip q.out (coordinateCycleLength next q) then 2 else 1)) ∧
      (0 < xs.length → (∀ phase ∈ schedule, phase.selfAllowed = false) →
        Nat.ModEq 2 (Finset.univ.filter fun q : CoordinateCycle next =>
          cycleFlip next flip q.out (coordinateCycleLength next q)).card schedule.length) := by
  obtain ⟨next, flip, hdvd, hparity⟩ := recurrent_window_signed_structure schedule xs hperiod
  refine ⟨next, flip, coordinateCycleLength_pos next, coordinateCycleLength_sum next, ?_, ?_⟩
  · rw [← coordinateSignedLCM_eq next flip]
    exact hdvd
  · intro hw hself
    apply (ZMod.natCast_eq_natCast_iff _ _ 2).mp
    rw [coordinateCycleParity_count, coordinateCycleParity_sum]
    exact hparity hw hself

end SymmetricMexWindow
