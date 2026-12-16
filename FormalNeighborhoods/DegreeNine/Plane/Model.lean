module

public import FormalNeighborhoods.DegreeNine.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus

/-!
# The plane cubic and its pole spaces

The three degree-three theta sections give projective coordinates on
the elliptic curve. The identity F(y) = X identifies multiplication by
the cubic equation with the inclusion of consecutive pole spaces.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open PowerSeries

/-- Complex polynomials in the three coordinates of the cubic embedding. -/
abbrev PlanePolynomial := MvPolynomial (Fin 3) ℂ

/-- The three Fourier-normalized theta sections defining the cubic embedding of the elliptic
boundary. -/
def coordinates (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) : Vec 3 :=
  fun j ↦ (theta τ hτ j).val z

/-- A smooth cubic model of the elliptic boundary with formal lifts of its three coordinates in
the given wall chart. -/
structure PlaneModel (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) where
  F : PlanePolynomial
  cubic : F.IsHomogeneous 3
  /-- The gradient criterion used by
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.smoothOfRelativeDimension`. -/
  smooth : ∀ p : Vec 3, p ≠ 0 → MvPolynomial.aeval p F = 0 →
    ∃ i, MvPolynomial.aeval p (MvPolynomial.pderiv i F) ≠ 0
  baseFree : ∀ z, coordinates τ hτ z ≠ 0
  image : Set.range (fun z ↦ Projectivization.mk ℂ (coordinates τ hτ z) (baseFree z)) =
    TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F)
  fibers : ∀ z t, Projectivization.mk ℂ (coordinates τ hτ z) (baseFree z) =
    Projectivization.mk ℂ (coordinates τ hτ t) (baseFree t) ↔
    z - t ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice
  y : Fin 3 → Series
  regular : ∀ i, Regular (y i)
  boundary : ∀ i z, coeff 0 (y i) z = coordinates τ hτ z i
  normal : MvPolynomial.aeval y F = X
  poles : ∀ m : ℕ, Set.BijOn (MvPolynomial.aeval y)
    (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (3*m) : Set PlanePolynomial)
    {U | Numerator τ w m U}

/-- A plane model with normalized first wall and lifts of all leading sections. -/
def PlaneCubic (τ : ℂ) (hτ : 0 < τ.im) : Prop :=
  ∃ w : Walls, w 1 = seed ∧ Nonempty (PlaneModel τ hτ w) ∧ Lifts τ w

end DegreeNine
