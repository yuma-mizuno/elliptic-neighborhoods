module

public import FormalNeighborhoods.Deformation.Scale.Basic
public import FormalNeighborhoods.Analytic.Rees.Uniqueness
public import FormalNeighborhoods.Deformation.WeightedAnalytic
public import FormalNeighborhoods.Deformation.Values

/-!
# Polynomiality of weighted analytic deformations

An analytic liftable wall family admitting the specified weighted equations has weighted-homogeneous polynomial coefficients. This connects analytic families to the polynomial deformation coordinates.
-/

public section
noncomputable section
namespace FormalNeighborhoods.Deformation
open MvPolynomial
variable {d : Data} {μ : ℝ} {m n : ℕ} {r k : ℕ}
variable (D : ThetaCone d r k) (μ : ℝ)
  (P : ParameterIndex d → Fin k → MvPolynomial (Fin r) ℂ)
  (hP : ∀ i j, (weight i ≤ D.e j ∧
    IsWeightedHomogeneous D.w (P i j) (D.e j - weight i)) ∨ P i j = 0)

include hP in
/-- An analytic-at-zero family admitting the specified deformed equations is represented by
weighted-homogeneous wall polynomials. -/
theorem polynomial_of_analytic (H : Params d → Walls d)
    (eH : ∀ m j, AnalyticAt ℂ (fun t ↦ H t m j) 0)
    (hH : ∀ t, Nonempty (PoleReesPresentation (H t) μ D.w D.x
      (weightedDeformationEquations weight D.R P t))) :
    ∃ A : (m : ℕ) → Fin (d.n * m) → MvPolynomial (ParameterIndex d) ℂ,
      (∀ m j, IsWeightedHomogeneous weight (A m j) m) ∧
      (∀ t, LiftsAll (evaluateWall A t) μ) ∧
      ∀ (t : Params d) (h : Walls d),
        Nonempty (PoleReesPresentation h μ D.w D.x
          (weightedDeformationEquations weight D.R P t)) ↔ h = evaluateWall A t := by
  have uniq (t : Params d) (h : Walls d) :
      Nonempty (PoleReesPresentation h μ D.w D.x (weightedDeformationEquations weight D.R P t)) ↔
        h = H t := by
    refine ⟨?_,fun e ↦ e.symm ▸ hH t⟩
    rintro ⟨Q⟩
    exact PoleReesPresentation.wall_unique D _ (equations_homogeneous D hP t)
      (equations_specialize D P t) Q (Classical.choice (hH t))
  have hs (c : ℂ) (t : Params d) :
      H (fun i ↦ c ^ weight i * t i) = Walls.scale c (H t) :=
    ((uniq _ _).mp ((Classical.choice (hH t)).scale (D := D) hP c)).symm
  have poly (m : ℕ) (j : Fin (d.n*m)) :=
    (eH m j).exists_isWeightedHomogeneous_eval_eq weight weight_pos (m := m)
      (fun c t ↦ congrFun (congrFun (hs c t) m) j)
  choose A ha ea using poly
  have eq (t : Params d) : evaluateWall A t = H t :=
    funext fun m ↦ funext fun j ↦ ea m j t
  refine ⟨A,ha,fun t ↦ ?_,fun t h ↦ by rw [eq]; exact uniq t h⟩
  obtain ⟨h,hh,hG⟩ := D.exists_poleReesPresentation μ _ (equations_homogeneous D hP t)
    (equations_specialize D P t)
  rw [eq,← (uniq _ _).mp hG]
  exact hh

end FormalNeighborhoods.Deformation
