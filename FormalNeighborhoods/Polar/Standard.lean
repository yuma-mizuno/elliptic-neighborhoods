module

public import FormalNeighborhoods.Polar.Leading
public import FormalNeighborhoods.Polar.LiftProduct

/-! Standard projection and product for the ordered wall model. -/

public section
noncomputable section
namespace FormalNeighborhoods
variable {d : Data}

/-- The standard value identifies polar classes with theta coordinate vectors by an equivalence. -/
theorem existsUnique_polarProjection (h : Walls d) (μ : ℝ) (m : ℕ)
    {ss : List ℚ} (hs : IsSlopeList d μ m ss) :
    ∃ e : {F // IsPolarClass h μ m F} ≃ ThetaVector d.n m,
      ∀ F x, IsStandardValue h m ss F.val x ↔ e F = x :=
  existsUnique_polarProjection_of_leading h μ m (exists_polar_leading h μ) hs

/-- Truncation of full pole numerators onto all polar classes of height `M` is surjective exactly
when leading theta sections lift through height `M`. -/
theorem truncation_onto_iff (h : Walls d) (μ : ℝ) (M : ℕ) :
    (∀ F, IsPolarClass h μ M F → ∃ U, IsPoleNumerator h μ M U ∧ EqBelow (M+1) U F) ↔
      LiftsThrough h μ M :=
  truncation_onto_iff_of_leading h μ (exists_polar_leading h μ) M

/-- When leading sections lift through height `a + b`, there is a unique bilinear product defined
by multiplication of their standard lifts. -/
theorem existsUnique_standardProduct {d : Data} (h : Walls d) (μ : ℝ) (a b : ℕ)
    (hlift : LiftsThrough h μ (a+b)) :
    ∃! α : ThetaProduct d.n a b, IsProjectedProduct (IsStandardLift h μ) α :=
  existsUnique_standardProduct_of_leading h μ a b (exists_polar_leading h μ) hlift

end FormalNeighborhoods
