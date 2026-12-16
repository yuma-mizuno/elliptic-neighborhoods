module

public import FormalNeighborhoods.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Weighted presentations of the theta ring
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open MvPolynomial

/-- The equations generate the relation ideal and each weighted piece maps onto the
corresponding theta space. -/
def IsThetaPresentation {r : ℕ} (d : Data) (w : Fin r → ℕ)
    (x : Fin r → ℂ → ℂ) (F : Set (MvPolynomial (Fin r) ℂ)) : Prop :=
  let ev := MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) x
  RingHom.ker ev = Ideal.span F ∧
    ∀ m : ℕ, ev '' (weightedHomogeneousSubmodule ℂ w m : Set _) =
      (TauCeti.thetaSections (d.n * m) d.τ 0 0 : Set (ℂ → ℂ))

/-- A weighted complete intersection presentation of the theta ring. -/
structure ThetaCone (d : Data) (r k : ℕ) where
  codim : r = k + 2
  w : Fin r → ℕ
  positive : ∀ i, 0 < w i
  x : Fin r → ℂ → ℂ
  R : Fin k → MvPolynomial (Fin r) ℂ
  e : Fin k → ℕ
  homogeneous : ∀ j, IsWeightedHomogeneous w (R j) (e j)
  presentation : IsThetaPresentation d w x (Set.range R)

end FormalNeighborhoods
