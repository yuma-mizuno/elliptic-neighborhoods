module

public import FormalNeighborhoods.Polar.Defs

/-!
# The harmonic frame, Dolbeault operator and harmonic projection
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries
open scoped ContDiff ComplexConjugate Numerals

variable {d : Data}

/-- The Gaussian factor for the degree-m theta frame. -/
def frame (d : Data) (m : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (kappa / 2 * d.n * m * d.τ * (d.s z : ℂ)^2)
/-- The normalized conjugate basis function dual to a theta coordinate. -/
def eta (d : Data) (m : ℕ) (j : Fin (d.n*m)) (z : ℂ) : ℂ :=
  (Real.sqrt (2 * d.n * m * d.τ.im) : ℂ) *
    conj (frame d m z * (sigma d m j).val z)

/-- Write a harmonic potential in the holomorphic frame using the dual theta basis. -/
def thetaPotential (ξ : Walls d) : Series :=
  PowerSeries.mk fun m z ↦ -kappa⁻¹ * frame d m z *
    ∑ j : Fin (d.n*m), ξ m j * eta d m j z

/-- The normalized integral over the marked fundamental parallelogram. -/
def torusMean (d : Data) (f : ℂ → ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, f (r + s * d.τ)

/-- Extract a theta coordinate by averaging against a dual basis function. -/
def thetaPairing (d : Data) (k : ℕ) (f : ℂ → ℂ) (j : Fin (d.n * k)) : ℂ :=
  torusMean d fun z ↦ frame d k z * f z * eta d k j z

/-- The antiholomorphic derivative rescaled by the difference of the two periods τ̄ and τ. -/
def normalD (τ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(τ - conj τ) * TauCeti.conjWirtingerDeriv f z 1

namespace Series

/-- Apply the normalized antiholomorphic derivative coefficientwise. -/
def D (d : Data) (F : Series) : Series :=
  PowerSeries.mk fun m ↦ normalD d.τ (coeff m F)

/-- The holomorphic covariant derivative with the theta connection at each transverse degree. -/
def nabla (d : Data) (F : Series) : Series :=
  PowerSeries.mk fun m z ↦ TauCeti.wirtingerDeriv (coeff m F) z 1 -
    TauCeti.thetaConnectionForm d.n d.τ z * m * coeff m F z

end Series
open Series

/-- Pull back along a lattice translation with the normal multiplier in each degree. -/
def deckPull (d : Data) (l : ℤ × ℤ) (F : Series) : Series :=
  PowerSeries.mk fun m z ↦ d.factor l z ^ m * coeff m F (d.shift l z)

/-- The normalized antiholomorphic operator corrected by the Hamiltonian potential A. -/
def kernelOp (d : Data) (A F : Series) : Series :=
  D d F + euler A * nabla d F

/-- Pullback of d log v ∧ dz in the harmonic frame, with R = T/v. -/
def PreservesForm (d : Data) (A Z R : Series) : Prop :=
  let l := R + euler R
  let z := nabla d R - C (fun w ↦ TauCeti.thetaConnectionForm d.n d.τ w) * R
  let b := -D d R
  l * nabla d Z - z * euler Z = R ∧
  l * (-D d Z) - b * euler Z = R * euler A ∧
  z * (-D d Z) - b * nabla d Z = R * nabla d A

/-- The two coordinate functions lie in the deformed Dolbeault kernel.
The deck identities hold at every order, independently of any completion. -/
structure HarmonicChart (h : Walls d) (μ : ℝ) where
  c : Walls d
  Z : Series
  T : Series
  smoothZ : ∀ j, ContDiff ℝ ∞ (coeff j Z)
  smoothT : ∀ j, ContDiff ℝ ∞ (coeff j T)
  base : ∀ z : ℂ, coeff 0 Z z = z
  normal_zero : coeff 0 T = 0
  normal_one : coeff 1 T = 1
  kernelZ : kernelOp d (thetaPotential c) Z = 0
  kernelT : kernelOp d (thetaPotential c) T = 0
  form : PreservesForm d (thetaPotential c) Z (tail T)
  deckZ : ∀ M ss, IsSlopeList d μ M ss → ∀ (a : ℤ) (b : ℕ),
    EqBelow (M+1) (deckPull d (a, b) Z)
      (pull Z T ((standardStep h ss)^[b] (Series.base + C (fun _ ↦ (a : ℂ)))))
  deckT : ∀ M ss, IsSlopeList d μ M ss → ∀ (a : ℤ) (b : ℕ),
    EqBelow (M+1) (deckPull d (a, b) T) (pull Z T ((standardStep h ss)^[b] X))

/-- Clear the transformed pole before taking the torus mean and the projections
onto positive theta levels. Only the jet through order m contributes. -/
def IsHarmonicValue {h : Walls d} {μ : ℝ} (s : HarmonicChart h μ)
    (m : ℕ) (F : Series) (x : ThetaVector d.n m) : Prop :=
  ∃ U : Series, EqBelow (m+1) (Series.tail s.T ^ m * U) (Series.pull s.Z s.T F) ∧
    x.1 = torusMean d (coeff m U) ∧
    ∀ i, x.2 i = thetaPairing d i.1.val (coeff (m - i.1.val) U) i.2

/-- A full pole numerator with the specified harmonic coordinates. -/
def IsHarmonicLift {h : Walls d} {μ : ℝ} (s : HarmonicChart h μ)
    (m : ℕ) (U : Series) (x : ThetaVector d.n m) : Prop :=
  IsPoleNumerator h μ m U ∧ IsHarmonicValue s m U x

theorem frame_metric (d : Data) (m : ℕ) (z : ℂ) :
    ‖frame d m z‖ ^ 2 = TauCeti.thetaMetric (d.n * (m : ℤ)) d.τ z := by
  rw [frame, Complex.norm_exp, sq, ← Real.exp_add, TauCeti.thetaMetric_def]
  congr 1
  simp [kappa, Data.s, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, pow_two]
  have hy := d.hτ.ne'
  field_simp
  ring

theorem coeff_zero_thetaPotential (h : Walls d) : coeff 0 (thetaPotential h) = 0 := by
  ext z
  simp [thetaPotential]

end FormalNeighborhoods
