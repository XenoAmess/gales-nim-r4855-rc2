module

public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace GalesNim

structure Position where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def live (n : Nat) : Nat := if n = 0 then 0 else 1

def active (x : Position) : Prop :=
  2 ≤ live x.a + live x.b + live x.c + live x.d

def mass (x : Position) : Nat := x.a + x.b + x.c + x.d

def Move (x y : Position) : Prop :=
  active x ∧
    ((y.a < x.a ∧ y.b = x.b ∧ y.c = x.c ∧ y.d = x.d) ∨
     (y.a = x.a ∧ y.b < x.b ∧ y.c = x.c ∧ y.d = x.d) ∨
     (y.a = x.a ∧ y.b = x.b ∧ y.c < x.c ∧ y.d = x.d) ∨
     (y.a = x.a ∧ y.b = x.b ∧ y.c = x.c ∧ y.d < x.d))

theorem move_decreases_mass {x y : Position} (h : Move x y) : mass y < mass x := by
  rcases h.2 with h | h | h | h <;> rcases h with ⟨h₁, h₂, h₃, h₄⟩ <;>
    unfold mass <;> omega

def Losing (x : Position) : Prop := ∀ y, Move x y → ¬ Losing y
termination_by mass x
decreasing_by exact move_decreases_mass ‹Move x y›

theorem terminal_loses {x : Position} (h : ¬ active x) : Losing x := by
  rw [Losing]
  intro y move
  exact False.elim (h move.1)

theorem fourth_move {a b c d e : Nat}
    (active_x : active ⟨a, b, c, d⟩) (decrease : e < d) :
    Move ⟨a, b, c, d⟩ ⟨a, b, c, e⟩ :=
  ⟨active_x, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, decrease⟩))⟩

theorem completion_unique {a b c d e : Nat}
    (two_live : 2 ≤ live a + live b + live c)
    (p : Losing ⟨a, b, c, d⟩) (q : Losing ⟨a, b, c, e⟩) : d = e := by
  rcases Nat.lt_trichotomy d e with h | h | h
  · rw [Losing] at q
    have active_e : active ⟨a, b, c, e⟩ := by
      unfold active
      change 2 ≤ live a + live b + live c + live e
      omega
    exact False.elim (q _ (fourth_move active_e h) p)
  · exact h
  · rw [Losing] at p
    have active_d : active ⟨a, b, c, d⟩ := by
      unfold active
      change 2 ≤ live a + live b + live c + live d
      omega
    exact False.elim (p _ (fourth_move active_d h) q)

/-- The numerical characterization of the least excluded value. -/
def IsMex (S : Nat → Prop) (d : Nat) : Prop :=
  ¬ S d ∧ ∀ e, e < d → S e

theorem IsMex.unique {S : Nat → Prop} {d e : Nat}
    (hd : IsMex S d) (he : IsMex S e) : d = e := by
  rcases Nat.lt_trichotomy d e with h | h | h
  · exact (hd.1 (he.2 d h)).elim
  · exact h
  · exact (he.1 (hd.2 e h)).elim

private theorem mex_below {S : Nat → Prop} (n : Nat) (hn : ¬ S n) :
    ∃ d, IsMex S d := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ e, e < n ∧ ¬ S e
    · obtain ⟨e, he, hf⟩ := h
      exact ih e he hf
    · exact ⟨n, hn, fun e he => Classical.byContradiction (fun hf => h ⟨e, he, hf⟩)⟩

private theorem list_has_upper_bound (xs : List Nat) : ∃ n, ∀ e ∈ xs, e < n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max (x + 1) n, ?_⟩
    intro e hm
    rcases List.mem_cons.mp hm with he | he
    · subst e
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (hn e he) (Nat.le_max_right _ _)

theorem IsMex.exists_of_list (xs : List Nat) : ∃ d, IsMex (fun e => e ∈ xs) d := by
  obtain ⟨n, hn⟩ := list_has_upper_bound xs
  exact mex_below n (fun h => Nat.lt_irrefl n (hn n h))

/-- Values reached by reducing one of the three fixed heaps. -/
def SmallerCompletion (a b c d : Nat) : Prop :=
  (∃ i, i < a ∧ Losing ⟨i, b, c, d⟩) ∨
  (∃ j, j < b ∧ Losing ⟨a, j, c, d⟩) ∨
  (∃ k, k < c ∧ Losing ⟨a, b, k, d⟩)

theorem losing_iff_mex {a b c d : Nat} (h : 2 ≤ live a + live b + live c) :
    Losing ⟨a, b, c, d⟩ ↔ IsMex (SmallerCompletion a b c) d := by
  have ha (e : Nat) : active ⟨a, b, c, e⟩ := by
    change 2 ≤ live a + live b + live c + live e
    omega
  have smaller_iff {e : Nat} : SmallerCompletion a b c e ↔
      ∃ y, Move ⟨a, b, c, e⟩ y ∧ y.d = e ∧ Losing y := by
    constructor
    · rintro (⟨i, hi, hp⟩ | ⟨j, hj, hp⟩ | ⟨k, hk, hp⟩)
      · exact ⟨⟨i, b, c, e⟩, ⟨ha e, Or.inl ⟨hi, rfl, rfl, rfl⟩⟩, rfl, hp⟩
      · exact ⟨⟨a, j, c, e⟩, ⟨ha e, Or.inr (Or.inl ⟨rfl, hj, rfl, rfl⟩)⟩, rfl, hp⟩
      · exact ⟨⟨a, b, k, e⟩, ⟨ha e, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hk, rfl⟩))⟩, rfl, hp⟩
    · rintro ⟨⟨i, j, k, l⟩, ⟨_, hm⟩, hl, hp⟩
      change l = e at hl
      change (i < a ∧ j = b ∧ k = c ∧ l = e) ∨ (i = a ∧ j < b ∧ k = c ∧ l = e) ∨
        (i = a ∧ j = b ∧ k < c ∧ l = e) ∨ (i = a ∧ j = b ∧ k = c ∧ l < e) at hm
      subst l
      rcases hm with ⟨hi, rfl, rfl, _⟩ | ⟨rfl, hj, rfl, _⟩ | ⟨rfl, rfl, hk, _⟩ | ⟨_, _, _, hl⟩
      · exact Or.inl ⟨i, hi, hp⟩
      · exact Or.inr (Or.inl ⟨j, hj, hp⟩)
      · exact Or.inr (Or.inr ⟨k, hk, hp⟩)
      · exact False.elim (Nat.lt_irrefl _ hl)
  have lower_fourth {e : Nat} {y : Position} (hy : Move ⟨a, b, c, e⟩ y) (hne : y.d ≠ e) :
      y = ⟨a, b, c, y.d⟩ ∧ y.d < e := by
    rcases hy.2 with ⟨_, _, _, heq⟩ | ⟨_, _, _, heq⟩ | ⟨_, _, _, heq⟩ | ⟨hi, hj, hk, hlt⟩
    · exact (hne heq).elim
    · exact (hne heq).elim
    · exact (hne heq).elim
    · cases y
      dsimp at hi hj hk
      subst_vars
      exact ⟨rfl, hlt⟩
  constructor
  · intro hp
    rw [Losing] at hp
    refine ⟨?_, ?_⟩
    · intro hm
      obtain ⟨y, hy, _, hlose⟩ := smaller_iff.mp hm
      exact hp y hy hlose
    · intro e he
      apply Classical.byContradiction
      intro hn
      apply hp _ (fourth_move (ha d) he)
      rw [Losing]
      intro y hy hlose
      by_cases hy'' : y.d = e
      · exact hn (smaller_iff.mpr ⟨y, hy, hy'', hlose⟩)
      · obtain ⟨hyshape, hlt⟩ := lower_fourth hy hy''
        exact hp _ (fourth_move (ha d) (Nat.lt_trans hlt he)) (hyshape ▸ hlose)
  · rintro ⟨hnot, hsmall⟩
    rw [Losing]
    intro y hy hlose
    by_cases he : y.d = d
    · exact hnot (smaller_iff.mpr ⟨y, hy, he, hlose⟩)
    · obtain ⟨hyshape, hlt⟩ := lower_fourth hy he
      obtain ⟨z, hz, _, hzl⟩ := smaller_iff.mp (hsmall y.d hlt)
      have hprevious : Losing ⟨a, b, c, y.d⟩ := hyshape ▸ hlose
      rw [Losing] at hprevious
      exact hprevious z hz hzl

private theorem live_le_one (n : Nat) : live n ≤ 1 := by
  simp only [live]
  split <;> decide

theorem completion_unique_of_live {a b c d e : Nat}
    (h : 0 < live a + live b + live c)
    (hd : Losing ⟨a, b, c, d⟩) (he : Losing ⟨a, b, c, e⟩) : d = e := by
  by_cases htwo : 2 ≤ live a + live b + live c
  · exact completion_unique htwo hd he
  · have hzero : Losing ⟨a, b, c, 0⟩ := terminal_loses (by
      change ¬ 2 ≤ live a + live b + live c + live 0
      simpa [live] using htwo)
    have eq_zero {z : Nat} (hz : Losing ⟨a, b, c, z⟩) : z = 0 := by
      by_cases hpos : z = 0
      · exact hpos
      · have hzactive : active ⟨a, b, c, z⟩ := by
          change 2 ≤ live a + live b + live c + live z
          simp only [live, if_neg hpos] at ⊢
          simp only [live] at h
          omega
        rw [Losing] at hz
        exact (hz _ (fourth_move hzactive (Nat.pos_of_ne_zero hpos)) hzero).elim
    exact (eq_zero hd).trans (eq_zero he).symm

private theorem axis_completions (n : Nat) (P : Nat → Nat → Prop)
    (exists_p : ∀ i, i < n → ∃ d, P i d)
    (unique_p : ∀ i, i < n → ∀ {d e}, P i d → P i e → d = e) :
    ∃ xs : List Nat, ∀ d, d ∈ xs ↔ ∃ i, i < n ∧ P i d := by
  let f (i : Fin n) := Classical.choose (exists_p i.val i.isLt)
  have hf (i : Fin n) : P i.val (f i) := Classical.choose_spec (exists_p i.val i.isLt)
  refine ⟨List.ofFn f, fun d => List.mem_ofFn.trans ?_⟩
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, i.isLt, hf i⟩
  · rintro ⟨i, hi, hp⟩
    exact ⟨⟨i, hi⟩, unique_p i hi (hf ⟨i, hi⟩) hp⟩

theorem completion_exists (a b c : Nat) :
    ∃ d, Losing ⟨a, b, c, d⟩ := by
  by_cases htwo : 2 ≤ live a + live b + live c
  · have ha : 0 < live b + live c := by have := live_le_one a; omega
    have hb : 0 < live a + live c := by have := live_le_one b; omega
    have hc : 0 < live a + live b := by have := live_le_one c; omega
    obtain ⟨as, has⟩ := axis_completions a (fun i d => Losing ⟨i, b, c, d⟩)
      (fun i _ => completion_exists i b c)
      (fun i _ => completion_unique_of_live (a := i) (b := b) (c := c) (by omega))
    obtain ⟨bs, hbs⟩ := axis_completions b (fun j d => Losing ⟨a, j, c, d⟩)
      (fun j _ => completion_exists a j c)
      (fun j _ => completion_unique_of_live (a := a) (b := j) (c := c) (by omega))
    obtain ⟨cs, hcs⟩ := axis_completions c (fun k d => Losing ⟨a, b, k, d⟩)
      (fun k _ => completion_exists a b k)
      (fun k _ => completion_unique_of_live (a := a) (b := b) (c := k) (by omega))
    obtain ⟨d, hd⟩ := IsMex.exists_of_list (as ++ (bs ++ cs))
    have mem_iff (e : Nat) : e ∈ as ++ (bs ++ cs) ↔ SmallerCompletion a b c e := by
      simp [List.mem_append, has, hbs, hcs, SmallerCompletion]
    exact ⟨d, (losing_iff_mex htwo).mpr
      ⟨fun hn => hd.1 ((mem_iff d).mpr hn), fun e he => (mem_iff e).mp (hd.2 e he)⟩⟩
  · refine ⟨0, terminal_loses ?_⟩
    change ¬ 2 ≤ live a + live b + live c + live 0
    simpa [live] using htwo
termination_by a + b + c
decreasing_by all_goals omega

/-- The unique losing completion when at least one fixed heap is positive. -/
noncomputable def completion (a b c : Nat) : Nat :=
  Classical.choose (completion_exists a b c)

theorem completion_losing {a b c : Nat} : Losing ⟨a, b, c, completion a b c⟩ :=
  Classical.choose_spec (completion_exists a b c)

theorem losing_iff_completion {a b c d : Nat} (h : 0 < live a + live b + live c) :
    Losing ⟨a, b, c, d⟩ ↔ d = completion a b c := by
  exact ⟨fun hd => completion_unique_of_live h hd completion_losing,
    fun hd => hd.symm ▸ completion_losing⟩

theorem completion_mex {a b c : Nat} (h : 2 ≤ live a + live b + live c) :
    IsMex (fun d => (∃ i, i < a ∧ d = completion i b c) ∨
                    (∃ j, j < b ∧ d = completion a j c) ∨
                    (∃ k, k < c ∧ d = completion a b k)) (completion a b c) := by
  have ha (i : Nat) : 0 < live i + live b + live c := by have := live_le_one a; omega
  have hb (j : Nat) : 0 < live a + live j + live c := by have := live_le_one b; omega
  have hc (k : Nat) : 0 < live a + live b + live k := by have := live_le_one c; omega
  simpa only [IsMex, SmallerCompletion, losing_iff_completion (ha _), losing_iff_completion (hb _),
    losing_iff_completion (hc _)] using (losing_iff_mex h).mp completion_losing

private theorem losing_under_exchange (swap : Position → Position)
    (involutive : ∀ x, swap (swap x) = x)
    (preserves_move : ∀ {x y}, Move x y → Move (swap x) (swap y)) (x : Position) :
    Losing x ↔ Losing (swap x) := by
  constructor
  · intro hp
    rw [Losing] at hp ⊢
    intro y hm hlose
    have hback : Move x (swap y) := involutive x ▸ preserves_move hm
    have hbackLose : Losing (swap (swap y)) := (involutive y).symm ▸ hlose
    exact hp _ hback ((losing_under_exchange swap involutive preserves_move (swap y)).mpr hbackLose)
  · intro hp
    rw [Losing] at hp ⊢
    intro y hm hlose
    exact hp _ (preserves_move hm) ((losing_under_exchange swap involutive preserves_move y).mp hlose)
termination_by mass x
decreasing_by
  · exact move_decreases_mass hback
  · exact move_decreases_mass hm

private def exchangeAB (x : Position) : Position := ⟨x.b, x.a, x.c, x.d⟩
private def exchangeBC (x : Position) : Position := ⟨x.a, x.c, x.b, x.d⟩
private def exchangeCD (x : Position) : Position := ⟨x.a, x.b, x.d, x.c⟩

theorem losing_exchange_ab {a b c d : Nat} :
    Losing ⟨a, b, c, d⟩ ↔ Losing ⟨b, a, c, d⟩ :=
  losing_under_exchange exchangeAB (fun _ => rfl) (by
    intro x y hm
    simp only [Move, active, exchangeAB] at hm ⊢
    obtain ⟨hactive, hmove⟩ := hm
    refine ⟨by omega, ?_⟩
    rcases hmove with h | h | h | h <;> omega) ⟨a, b, c, d⟩

theorem losing_exchange_bc {a b c d : Nat} :
    Losing ⟨a, b, c, d⟩ ↔ Losing ⟨a, c, b, d⟩ :=
  losing_under_exchange exchangeBC (fun _ => rfl) (by
    intro x y hm
    simp only [Move, active, exchangeBC] at hm ⊢
    obtain ⟨hactive, hmove⟩ := hm
    refine ⟨by omega, ?_⟩
    rcases hmove with h | h | h | h <;> omega) ⟨a, b, c, d⟩

theorem losing_exchange_cd {a b c d : Nat} :
    Losing ⟨a, b, c, d⟩ ↔ Losing ⟨a, b, d, c⟩ :=
  losing_under_exchange exchangeCD (fun _ => rfl) (by
    intro x y hm
    simp only [Move, active, exchangeCD] at hm ⊢
    obtain ⟨hactive, hmove⟩ := hm
    refine ⟨by omega, ?_⟩
    rcases hmove with h | h | h | h <;> omega) ⟨a, b, c, d⟩

theorem losing_iff_companion {a b c d : Nat} (h : 0 < live a + live c + live d) :
    Losing ⟨a, b, c, d⟩ ↔ b = completion a c d :=
  (losing_exchange_bc.trans losing_exchange_cd).trans (losing_iff_completion h)

theorem section_involutive {a b : Nat} (h : 0 < live a + live b) (c : Nat) :
    completion a b (completion a b c) = c := by
  exact ((losing_iff_completion (by omega)).mp (losing_exchange_cd.mp completion_losing)).symm

end GalesNim
