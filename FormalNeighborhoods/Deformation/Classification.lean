module

public import FormalNeighborhoods.Deformation.Criteria
public import FormalNeighborhoods.Deformation.Construction

/-!
# Classification of low-degree liftable walls

Values on the theta bracket quotient give polynomial coordinates on all liftable walls. A weighted theta-cone presentation realizes those parameters in the equations of the pole filtration.
-/

public section
noncomputable section
namespace FormalNeighborhoods
open MvPolynomial
variable {d : Data} {r k : ℕ}

/-- For a normal bundle of degree at most four, the wall values on quotient representatives
parametrize all liftable walls by weighted polynomials. -/
theorem liftable_walls_polynomial {d : Data} (hn : d.n ≤ 4) (μ : ℝ) :
    let I := ParameterIndex d
    let w : I → ℕ := fun i ↦ i.1.val + 1
    ∃ (s : (i : I) → ThetaPiece d (w i))
      (P : (m : ℕ) → Fin (d.n * m) → MvPolynomial I ℂ),
      (∀ j : Fin 6, ∃ B : Module.Basis (Fin (Module.finrank ℂ (PoissonQuotient d (j.val+1))))
          ℂ (PoissonQuotient d (j.val+1)),
        ∀ k, B k = (thetaBracketSpan d (j.val+1)).mkQ (s ⟨j,k⟩)) ∧
      (∀ m k, (P m k).IsWeightedHomogeneous w m) ∧
      ∀ (t : I → ℂ) (h : Walls d),
        (LiftsAll h μ ∧
          (∀ i, wallValue h (w i) (s i) = t i)) ↔
        (∀ m k, h m k = MvPolynomial.eval t (P m k)) := by
  obtain ⟨_,_,⟨D⟩⟩ := exists_thetaCone hn
  obtain ⟨H⟩ := D.deformation_input hn μ
  exact H.toWallFamily.polynomial

/-- The low-degree theta presentation gives weighted deformed equations, polynomial wall
coefficients, and polynomial parameter recovery. -/
theorem exists_weighted_deformation (hn : d.n ≤ 4) (μ : ℝ) (D : ThetaCone d r k) :
    let I := ParameterIndex d
    let wt : I → ℕ := fun i ↦ i.1.val + 1
    let J := Σ m : ℕ, Fin (d.n * m)
    ∃ (P : I → Fin k → MvPolynomial (Fin r) ℂ)
      (A : (m : ℕ) → Fin (d.n * m) → MvPolynomial I ℂ)
      (B : I → MvPolynomial J ℂ),
      (∀ i j, (wt i ≤ D.e j ∧ IsWeightedHomogeneous D.w (P i j) (D.e j - wt i)) ∨ P i j = 0) ∧
      (∀ m l, IsWeightedHomogeneous wt (A m l) m) ∧
      (∀ i, IsWeightedHomogeneous (fun j : J ↦ j.1) (B i) (wt i)) ∧
      ∀ (t : I → ℂ) (h : Walls d),
        let G := weightedDeformationEquations wt D.R P t
        (Nonempty (PoleReesPresentation h μ D.w D.x G) ↔
          ∀ m l, h m l = MvPolynomial.eval t (A m l)) ∧
        (Nonempty (PoleReesPresentation h μ D.w D.x G) ↔
          LiftsAll h μ ∧ ∀ i, t i = MvPolynomial.eval (fun j : J ↦ h j.1 j.2) (B i)) := by
  obtain ⟨H⟩ := D.deformation_input hn μ
  exact H.classification

end FormalNeighborhoods
