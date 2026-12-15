module

public import EllipticNeighborhoods.Hamilton.PeriodLimit

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Set
open scoped Topology ContDiff ComplexConjugate

def realDepth (d : Data) : ℝ := Real.log d.τ.im

theorem logVerticalParameter_realDepth (d : Data) :
    logVerticalParameter d (realDepth d) = conj d.τ := by
  rw [realDepth,logVerticalParameter,Real.exp_log d.hτ,verticalParameter]
  apply Complex.ext <;> simp

def strictEval (d : Data) (ξ : Walls d) (z : ℂ) (F : entireSeries) : ℂ⟦X⟧ :=
  (fieldCoordinate d ξ (d.s z) (conj d.τ) (exponentialBase z)).substAlgEquiv
    (evaluateSeries z F.val)

def strictRead (d : Data) (ξ : Walls d) (S : ℝ → entireSeries) : Series :=
  PowerSeries.mk fun m z ↦ coeff m (strictEval d ξ z (S (d.s z)))

theorem evaluateSeries_strictRead (d : Data) (ξ : Walls d) (S : ℝ → entireSeries) (z : ℂ) :
    evaluateSeries z (strictRead d ξ S) = strictEval d ξ z (S (d.s z)) := by
  ext j
  rw [coeff_evaluateSeries, strictRead,coeff_mk]

end EllipticNeighborhoods
