module

public import FormalNeighborhoods.Harmonic.Hamilton.PeriodLimit

/-!
# Evaluation at the conjugate period

The logarithmic vertical parameter has a distinguished real depth corresponding to the conjugate
period. At that depth the modified transverse coordinate allows fiberwise evaluation and
reassembly of transported series.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set
open scoped Topology ContDiff ComplexConjugate

/-- The logarithmic depth whose lower-half-plane parameter is the conjugate period. -/
def realDepth (d : Data) : ℝ := Real.log d.τ.im

theorem logVerticalParameter_realDepth (d : Data) :
    logVerticalParameter d (realDepth d) = conj d.τ := by
  rw [realDepth,logVerticalParameter,Real.exp_log d.hτ,verticalParameter]
  apply Complex.ext <;> simp

/-- Evaluate an entire series at a base point and substitute the modified normal coordinate at the
conjugate period. -/
def strictEval (d : Data) (ξ : Walls d) (z : ℂ) (F : entireSeries) : ℂ⟦X⟧ :=
  (fieldCoordinate d ξ (d.s z) (conj d.τ) (exponentialBase z)).substAlgEquiv
    (evaluateSeries z F.val)

/-- Reassemble an entire-series family into a series by strict evaluation along the normalized
horizontal coordinate of each base point. -/
def strictRead (d : Data) (ξ : Walls d) (S : ℝ → entireSeries) : Series :=
  PowerSeries.mk fun m z ↦ coeff m (strictEval d ξ z (S (d.s z)))

theorem evaluateSeries_strictRead (d : Data) (ξ : Walls d) (S : ℝ → entireSeries) (z : ℂ) :
    evaluateSeries z (strictRead d ξ S) = strictEval d ξ z (S (d.s z)) := by
  ext j
  rw [coeff_evaluateSeries, strictRead,coeff_mk]

end FormalNeighborhoods
