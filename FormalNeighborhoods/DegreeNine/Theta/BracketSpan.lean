module

public import FormalNeighborhoods.DegreeNine.Bridge
public import FormalNeighborhoods.Theta.Bracket.LowOrders

/-!
# Spanning theta sections by brackets in degree nine

At every height at least two, the brackets of sections of positive heights
span the whole theta section space. Thus the obstruction equations detect
every coordinate of the next wall row.
-/

public section
noncomputable section
namespace DegreeNine

/-- The positive-height theta brackets span every degree-nine section space of height at least
two. -/
theorem bracketsSpan (τ : ℂ) (hτ : 0 < τ.im) : BracketsSpan τ :=
  bracketsSpan_of_quotient_finrank τ hτ fun _ hm ↦
    FormalNeighborhoods.finrank_poissonQuotient_eq_zero_of_five_le (data τ hτ) (by change 5 ≤ 9; decide) hm

/-- At fixed height, the span of brackets from all ordered positive splittings equals the full
degree-nine theta section space. -/
theorem brackets_span (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) (hm : 2 ≤ m) :
    Submodule.span ℂ {u : Sections τ m |
      ∃ (a b : ℕ) (f : Sections τ a) (g : Sections τ b),
        0 < a ∧ 0 < b ∧ a+b = m ∧ u.val = bracket a b f.val g.val} = ⊤ :=
  bracketsSpan τ hτ m hm

end DegreeNine
