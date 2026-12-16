module

public import FormalNeighborhoods.Formal.Series
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Evaluation of series at a base point

Evaluating each coefficient of a transverse series at a fixed base point gives an ordinary
complex power series. The family of these evaluations separates series.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries

/-- Evaluate every coefficient of a series at a point of the additive base. -/
def evaluateSeries (z : ℂ) : Series →+* ℂ⟦X⟧ :=
  PowerSeries.map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z)

/-- Taking a coefficient commutes with evaluation at the base point. -/
@[simp] theorem coeff_evaluateSeries (z : ℂ) (F : Series) (m : ℕ) :
    coeff m (evaluateSeries z F) = coeff m F z := by
  rw [evaluateSeries, coeff_map]
  rfl

@[simp] theorem evaluateSeries_C (z : ℂ) (f : ℂ → ℂ) :
    evaluateSeries z (C f) = C (f z) := PowerSeries.map_C _ _

@[simp] theorem evaluateSeries_X (z : ℂ) : evaluateSeries z (X : Series) = X :=
  PowerSeries.map_X _

/-- Two series are equal if their evaluated power series agree at every base point. -/
theorem evaluateSeries_ext {F G : Series} (e : ∀ z, evaluateSeries z F = evaluateSeries z G) :
    F = G := by
  ext j z
  simpa only [coeff_evaluateSeries] using congrArg (coeff j) (e z)

/-- Constant terms multiply under the Cauchy product. -/
theorem Series.coeff_zero_mul (F G : Series) : coeff 0 (F * G) = coeff 0 F * coeff 0 G := by
  simp

/-- Periodicity can be tested after coefficientwise evaluation. -/
theorem periodicSeries_iff_evaluateSeries (F : Series) :
    PeriodicSeries F ↔ ∀ z, evaluateSeries (z+1) F = evaluateSeries z F := by
  constructor
  · intro h z
    apply PowerSeries.ext
    intro j
    simpa only [coeff_evaluateSeries] using h j z
  · intro h j z
    simpa only [coeff_evaluateSeries] using congrArg (coeff j) (h z)

/-- A series is a unit precisely when its constant coefficient vanishes nowhere. -/
theorem Series.isUnit_iff {F : Series} : IsUnit F ↔ ∀ z, coeff 0 F z ≠ 0 := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, Pi.isUnit_iff]
  simp only [isUnit_iff_ne_zero]

end FormalNeighborhoods
