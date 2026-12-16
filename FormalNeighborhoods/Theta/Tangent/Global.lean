module

public import FormalNeighborhoods.Theta.LowDegree.Jacobian
public import FormalNeighborhoods.Theta.Jacobian.Pointwise

/-!
# Tangent vectors along the elliptic boundary

At each theta evaluation the Jacobian is surjective, and its kernel is the span of the weighted Euler direction and the derivative of the evaluation.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open MvPolynomial

variable {d : Data} {r k : ℕ}

private theorem surjective_jacobian_one {r : ℕ} (D : ThetaCone d r 1) (z : ℂ)
    {i : Fin r} (hi : eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (pderiv i (D.R 0)) z ≠ 0) :
    Function.Surjective (D.jacobianAt z) := by
  classical
  intro t
  let a := eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (pderiv i (D.R 0)) z
  refine ⟨Pi.single i (t 0 / a),?_⟩
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  rw [hj,ThetaCone.jacobianAt_apply,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    change a * (t 0 / a) = _
    rw [mul_comm,div_mul_cancel₀ _ hi]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,mul_zero]
  · simp

private theorem surjective_jacobian_two (D : ThetaCone d 4 2) (z : ℂ)
    (h : let J (j : Fin 2) (i : Fin 4) :=
      eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (pderiv i (D.R j)) z
      J 0 0 * J 1 1 - J 0 1 * J 1 0 ≠ 0) : Function.Surjective (D.jacobianAt z) := by
  intro t
  let J (j : Fin 2) (i : Fin 4) := eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (pderiv i (D.R j)) z
  let Δ := J 0 0 * J 1 1 - J 0 1 * J 1 0
  let c := (t 0 * J 1 1 - J 0 1 * t 1) / Δ
  let a := (J 0 0 * t 1 - t 0 * J 1 0) / Δ
  have hh : Δ ≠ 0 := h
  refine ⟨![c,a,0,0],?_⟩
  funext j
  rw [ThetaCone.jacobianAt_apply]
  fin_cases j
  · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,Fin.sum_univ_zero,
      add_zero, mul_zero]
    change J 0 0 * c + J 0 1 * a = t 0
    dsimp only [c,a]
    field_simp [hh]
    dsimp only [Δ]
    ring
  · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,Fin.sum_univ_zero,
      add_zero, mul_zero]
    change J 1 0 * c + J 1 1 * a = t 1
    dsimp only [c,a]
    field_simp [hh]
    dsimp only [Δ]
    ring

private theorem cubic_jacobianAt_surjective (d : Data) (hn : d.n = 3) (z : ℂ) :
    Function.Surjective ((CubicPresentation.thetaCone d hn).jacobianAt z) := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let x (i : Fin 3) := CubicPresentation.coordinates τ i z
  have hx : x ≠ 0 := CubicPresentation.coordinates_baseFree τ z
  have he : aeval x (CubicPresentation.equation τ) = 0 := by
    have hh := congrFun (CubicPresentation.evaluate_equation τ) z
    rw [CubicPresentation.evaluate_at] at hh
    simpa [x,aeval_eq_eval] using hh
  obtain ⟨i,hi⟩ := CubicPresentation.equation_smooth τ x hx he
  refine surjective_jacobian_one _ z (i := i) ?_
  have hD₁ : (CubicPresentation.thetaCone d hn).x = CubicPresentation.coordinates τ :=
    CubicPresentation.thetaCone_coordinates d hn
  have hD₂ : (CubicPresentation.thetaCone d hn).R 0 = CubicPresentation.equation τ :=
    CubicPresentation.thetaCone_equation d hn
  rw [hD₁,hD₂,evaluate_functions_at]
  simpa [x,aeval_eq_eval] using hi

/-- The Jacobian is surjective at every theta evaluation on the elliptic boundary. -/
theorem ThetaCone.jacobianAt_surjective (D : ThetaCone d r k) (z : ℂ) :
    Function.Surjective (D.jacobianAt z) := by
  by_cases hz : EllipticPoleBasis.thetaOne ⟨d.τ,d.hτ⟩ z = 0
  · have aux {r' k' : ℕ} (D₀ : ThetaCone d r' k') (hs : Function.Surjective (D₀.jacobianAt z)) :
        Function.Surjective (D.jacobianAt z) := by
      apply D.jacobianAt_surjective_of_tangent z
      intro v hv
      exact ThetaCone.tangent_transfer D₀ z (fun w hw ↦
        D₀.tangent_of_jacobianAt_surjective z hs w (funext hw)) D v (fun j ↦ congrFun hv j)
    have hl := D.degree_le_four
    have hn : d.n = 1 ∨ d.n = 2 ∨ d.n = 3 ∨ d.n = 4 := by have := d.hn; omega
    rcases hn with h | h | h | h
    · obtain ⟨i,hi⟩ := WeierstrassPresentation.thetaCone_pderiv_at_theta_zero d .one h z hz
      exact aux _ (surjective_jacobian_one _ _ hi)
    · obtain ⟨i,hi⟩ := WeierstrassPresentation.thetaCone_pderiv_at_theta_zero d .two h z hz
      exact aux _ (surjective_jacobian_one _ _ hi)
    · exact aux _ (cubic_jacobianAt_surjective d h z)
    · exact aux _ (surjective_jacobian_two _ z (QuarticPresentation.thetaCone_pderiv_at_theta_zero d h z hz))
  · apply D.jacobianAt_surjective_of_tangent z
    intro v hv
    exact D.tangent_of_nonzero_theta z hz v (fun j ↦ congrFun hv j)

/-- A vector in the relation Jacobian kernel at a theta evaluation lies in the span of the
weighted Euler and base derivative vectors. -/
theorem ThetaCone.tangent_at (D : ThetaCone d r k) (z : ℂ) (v : Fin r → ℂ)
    (hv : D.jacobianAt z v = 0) :
    ∃ (a b : ℂ), ∀ i, v i = a * ((D.w i : ℂ) * D.x i z) + b * deriv (D.x i) z :=
  D.tangent_of_jacobianAt_surjective z (D.jacobianAt_surjective z) v hv

end FormalNeighborhoods
