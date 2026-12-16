module

public import FormalNeighborhoods.Deformation.Analytic.Criterion
public import FormalNeighborhoods.Formal.Family.NormalForm

/-!
# Analytic families of lifted relations

The weighted equations depend analytically on the deformation parameters. Compatible families of deck maps and normalized volume forms yield polynomial wall families for those equations.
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


/-- The deformed relations are polynomial in the parameters and analytic as a family of
polynomials. -/
theorem equations_analytic (p : Params d) (j : Fin k) :
    AnalyticPolynomialAt (fun t ↦ weightedDeformationEquations weight D.R P t j) p := by
  let c : Option (ParameterIndex d) → Params d → ℂ
    | none => fun _ ↦ 1
    | some i => fun t ↦ t i
  let g : Option (ParameterIndex d) → MvPolynomial (Unit ⊕ Fin r) ℂ
    | none => rename Sum.inr (D.R j)
    | some i => X (Sum.inl ()) ^ weight i * rename Sum.inr (P i j)
  have hc : ∀ i ∈ Finset.univ, AnalyticAt ℂ (c i) p := by
    rintro (_|i) _
    · exact analyticAt_const
    · exact (ContinuousLinearMap.proj i : Params d →L[ℂ] ℂ).analyticAt _
  simpa only [Fintype.sum_option, c, g, map_one, one_mul, weightedDeformationEquations,
    mul_assoc, add_comm] using AnalyticPolynomialAt.of_linear_combination hc g

include hP in
/-- A family of deck transitions with compatible normalized volumes gives weighted-homogeneous
wall polynomials realizing the specified equations. -/
theorem family_of_deck_volume
    (L : Params d → Fin r → Series) (T : Params d → ChartMap) (U : Params d → Series)
    (ha : ∀ p, JointAnalyticAt (fun t ↦ (T t).Z) p ∧
        JointAnalyticAt (fun t ↦ (T t).R) p ∧ JointAnalyticAt U p)
    (ht : ∀ t, (∀ i, PowerSeries.coeff 0 (L t i) = D.x i ∧ Entire (L t i) ∧ PeriodicSeries (L t i)) ∧
      (∀ j, poleNumeratorEval (L t) (weightedDeformationEquations weight D.R P t j) = 0) ∧
      (Entire (T t).Z ∧ Entire (T t).R ∧ PeriodicSeries ((T t).Z - Series.base) ∧
        PeriodicSeries (T t).R) ∧
      (PowerSeries.coeff 0 (T t).Z = (fun z ↦ z + d.τ) ∧ PowerSeries.coeff 0 (T t).R = d.factor (0,1)) ∧
      (∀ i, (T t).act (L t i) = (T t).R ^ D.w i * L t i) ∧
      (T t).IsVolume (U t) ∧ PowerSeries.coeff 0 (U t) = 1) :
    ∃ A : (m : ℕ) → Fin (d.n * m) → MvPolynomial (ParameterIndex d) ℂ,
      (∀ m j, IsWeightedHomogeneous weight (A m j) m) ∧
      (∀ t, LiftsAll (evaluateWall A t) μ) ∧
      ∀ (t : Params d) (h : Walls d),
        Nonempty (PoleReesPresentation h μ D.w D.x
          (weightedDeformationEquations weight D.R P t)) ↔ h = evaluateWall A t := by
  have hn (t : Params d) : ∃ (h : Walls d) (B : ChartMap), Normalizes (T t) (U t) 1 h μ B := by
    obtain ⟨_,_,hT,hT₀,_,hU,hU₀⟩ := ht t
    exact ChartMap.normalizes_at_cut hT hT₀.1
      ⟨differentiable_const 1,fun _ ↦ rfl,fun _ ↦ one_ne_zero,fun z ↦ by rw [hT₀.2]⟩ hU hU₀ μ
  choose H B hB using hn
  have e := normal_form_family_of_volume d.hn isOpen_univ (τ := fun _ : Params d ↦ d.τ)
    (fun _ ↦ d.hτ) (fun _ _ ↦ analyticAt_const) μ T B U H
    (fun p _ ↦ (ha p).1) (fun p _ ↦ (ha p).2.1) (fun p _ ↦ (ha p).2.2)
    (fun p _ ↦ (ht p).2.2.2.2.2.1.2.1) (fun p _ ↦ (ht p).2.2.2.2.2.2) (fun p _ ↦ hB p)
  refine polynomial_of_analytic D μ P hP H (fun m j ↦ e.2 m j 0 trivial) ?_
  intro t
  obtain ⟨hL,hLG,_,_,hCov,_⟩ := ht t
  have hg := equations_homogeneous D hP t
  obtain ⟨Y,hY,hGY⟩ := (hB t).transport_weighted D (fun i ↦ (hL i).2.1)
    (fun i ↦ (hL i).2.2) (fun i ↦ (hL i).1) hCov hg hLG
  exact ⟨⟨Y,hY,D.image_eq_of_poleNumerators hY,D.kernel_eq_of_equations (fun i ↦ (hY i).1)
    hg (equations_specialize D P t) hGY⟩⟩

end FormalNeighborhoods.Deformation
