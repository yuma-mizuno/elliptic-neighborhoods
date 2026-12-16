module

public import FormalNeighborhoods.DegreeNine.Bridge
public import FormalNeighborhoods.Polar.Scale

/-!
# Scaling the normal coordinate

The general dilation of pole numerators gives the degree-nine scaling action
through the comparison with the standard wall construction.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods
open FormalNeighborhoods.Walls (scaleRows)

/-- Dilating the transverse coordinate transports a numerator to the rescaled walls. -/
theorem numerator_scale {τ : ℂ} (hτ : 0 < τ.im) (c : ℂ) {w : Walls} {a : ℕ} {U : Series}
    (hU : Numerator τ w a U) : Numerator τ (scaleRows c w) a (dilate c U) :=
  (numerator_iff τ hτ _ _ _).mpr (dilate_pole c ((numerator_iff τ hτ _ _ _).mp hU))

/-- Existence of polar lifts is preserved by rescaling the formal normal coordinate. -/
theorem lifts_scale {τ c : ℂ} {w : Walls} (hτ : 0 < τ.im) (lift : Lifts τ w) :
    Lifts τ (scaleRows c w) := by
  intro a ha f
  obtain ⟨U, hU, h₀⟩ := lift a ha f
  exact ⟨dilate c U, numerator_scale hτ c hU, (coeff_zero_dilate c U).trans h₀⟩

end DegreeNine
