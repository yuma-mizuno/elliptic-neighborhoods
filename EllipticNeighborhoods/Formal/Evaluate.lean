module

public import EllipticNeighborhoods.Geometry.Atlas

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries

/-- Evaluate every coefficient of a series at a point of the additive base. -/
def evaluateSeries (z : ℂ) : Series →+* ℂ⟦X⟧ :=
  PowerSeries.map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z)

theorem coeff_evaluateSeries (z : ℂ) (F : Series) (m : ℕ) :
    coeff m (evaluateSeries z F) = coeff m F z := by
  rw [evaluateSeries, coeff_map]
  rfl

end EllipticNeighborhoods
