module

public import FormalNeighborhoods.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Sections

/-!
The lower half-plane equation completes the wall data. Its value at the conjugate period
supplies the coefficients of the harmonic potential in the dual theta basis.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open Filter PowerSeries TopologicalSpace
open scoped Topology ContDiff ComplexConjugate Manifold

variable {d : Data}

/-! ## Completion and theta coefficients -/

/-- The summand of `M*(u)` with indices `p` and `k − p`. -/
def starTerm (d : Data) (u : ℂ) (a b : ℕ) (i : Fin (d.n*a)) (j : Fin (d.n*b))
    (k p : ℤ) : ℂ :=
  if p % (↑(d.n*a) : ℤ) = i.val ∧ (k-p) % (↑(d.n*b) : ℤ) = j.val then
    Complex.exp (-kappa * u * (((a : ℂ) + b) * p - a * (k : ℂ))^2 /
      (2 * d.n * a * b * ((a : ℂ) + b)))
  else 0

/-- The series expansion of the conjugate theta multiplication matrix. -/
def ProductFormula (d : Data) : Prop :=
  ∀ (u : ℂ) (hu : u.im < 0) (a b : ℕ) (i : Fin (d.n*a)) (j : Fin (d.n*b))
      (k : Fin (d.n*(a+b))),
    let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
    HasSum (starTerm d u a b i j k.val) (conj (productCoeff e a b i j k))

/-- A single term of the Tate theta basis expansion on the additive cover. -/
def thetaTerm (d : Data) (m : ℕ) (j : Fin (d.n*m)) (z : ℂ) (p : ℤ) : ℂ :=
  if p % (↑(d.n*m) : ℤ) = j.val then
    Complex.exp (kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * z))
  else 0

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

theorem anomaly_one (u : ℂ) (h : Walls d) (k : Fin (d.n*1)) :
    anomaly d u h 1 k = 0 := by
  simp [anomaly]

end FormalNeighborhoods
