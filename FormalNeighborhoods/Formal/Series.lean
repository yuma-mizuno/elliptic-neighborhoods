module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.RingTheory.PowerSeries.Jet

/-!
# Transverse series and Taylor substitution
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

/-- A power series in the transverse coordinate with function coefficients on the base. -/
abbrev Series := PowerSeries (ℂ → ℂ)

open PowerSeries

/-- Equality of all transverse coefficients in degrees strictly below k. -/
abbrev EqBelow (k : ℕ) (F G : Series) : Prop :=
  PowerSeries.jet (ℂ → ℂ) k F = PowerSeries.jet (ℂ → ℂ) k G

/-- Every coefficient is holomorphic on the entire base plane. -/
def Entire (F : Series) : Prop := ∀ j z, AnalyticAt ℂ (coeff j F) z
/-- Every coefficient descends to the cylinder with first period 1. -/
def PeriodicSeries (F : Series) : Prop := ∀ j, Function.Periodic (coeff j F) (1 : ℂ)
/-- The average over one real period of the m-th transverse coefficient. -/
def transverseCT (m : ℕ) (F : Series) : ℂ := ∫ r : ℝ in 0..1, coeff m F (r : ℂ)

/-- Differentiate each coefficient in the complex base coordinate. -/
def dz (F : Series) : Series := PowerSeries.mk fun m ↦ deriv (coeff m F)

namespace Series
/-- The base coordinate regarded as a constant transverse series. -/
def base : Series := C (R := ℂ → ℂ) id

/-- Taylor expansion in the moving base coordinate. Both Z − Z₀ and V
have positive transverse order, so only finitely many terms enter each jet. -/
def pull (Z V F : Series) : Series :=
  let z₀ := coeff 0 Z
  PowerSeries.mk fun m z ↦
    ∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1-j),
      iteratedDeriv k (coeff j F) (z₀ z) / k.factorial *
        coeff m ((Z - C z₀)^k * V^j) z

/-- Remove the constant term and divide the remaining series by the transverse variable. -/
def tail (V : Series) : Series := PowerSeries.mk fun k ↦ coeff (k+1) V
end Series

end FormalNeighborhoods
