module

public import FormalNeighborhoods.Polar.Defs
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Homogenization and the pole filtration
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open MvPolynomial

/-- The original generator weights extended by a transverse variable of weight one. -/
def coneWeights {r : ℕ} (w : Fin r → ℕ) : Unit ⊕ Fin r → ℕ :=
  Sum.elim (fun _ ↦ 1) w

/-- Evaluate cone polynomials at the transverse variable and the chosen pole numerators. -/
def poleNumeratorEval {r : ℕ} (L : Fin r → Series) :
    MvPolynomial (Unit ⊕ Fin r) ℂ →+* Series :=
  eval₂Hom (algebraMap ℂ Series) (Sum.elim (fun _ ↦ PowerSeries.X) L)

/-- The image and kernel in each degree present the pole filtration. -/
structure PoleReesPresentation {d : Data} (h : Walls d) (μ : ℝ) {r k : ℕ}
    (w : Fin r → ℕ) (x : Fin r → ℂ → ℂ) (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ) where
  lifts : Fin r → Series
  lift_spec : ∀ i, PowerSeries.coeff 0 (lifts i) = x i ∧ IsPoleNumerator h μ (w i) (lifts i)
  image_eq : ∀ m,
    poleNumeratorEval lifts '' (weightedHomogeneousSubmodule ℂ (coneWeights w) m : Set _) =
      {U | IsPoleNumerator h μ m U}
  kernel_eq : ∀ m p, IsWeightedHomogeneous (coneWeights w) p m →
    (poleNumeratorEval lifts p = 0 ↔ p ∈ Ideal.span (Set.range G))

/-- Perturb the defining relations by parameter terms homogenized with the transverse variable. -/
def weightedDeformationEquations {I : Type*} [Fintype I] {r k : ℕ}
    (v : I → ℕ) (R : Fin k → MvPolynomial (Fin r) ℂ)
    (P : I → Fin k → MvPolynomial (Fin r) ℂ) (t : I → ℂ) :
    Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ :=
  fun j ↦ rename Sum.inr (R j) +
    ∑ i : I, C (t i) * X (Sum.inl ()) ^ v i * rename Sum.inr (P i j)

end FormalNeighborhoods
