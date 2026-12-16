module

public import Mathlib.Data.ZMod.Basic

/-! # Representatives of residues as finite indices -/

public section

/-- The inverse equivalence with finite indices selects the least nonnegative representative. -/
theorem ZMod.finEquiv_symm_val {n : ℕ} [NeZero n] (x : ZMod n) :
    ((ZMod.finEquiv n).symm x).val = x.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl
