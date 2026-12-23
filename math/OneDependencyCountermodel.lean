module

@[expose] public section

/-! Additive periods starting from a specified index. -/

namespace OneDependencyCountermodel

/-- Translating the argument by the period translates the value by the same
amount at each argument in the tail. -/
def PeriodFrom (f : Nat → Nat) (start period : Nat) : Prop :=
  ∀ c, start ≤ c → f (c + period) = f c + period

end OneDependencyCountermodel
