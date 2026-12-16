module

public import FormalNeighborhoods.DegreeNine.Bridge
public import FormalNeighborhoods.DegreeNine.Plane.Boundary
public import FormalNeighborhoods.Formal.Wall.Coboundary
public import FormalNeighborhoods.Formal.PeriodicEvaluation
public import FormalNeighborhoods.Theta.Cubic.Coboundary

/-! # The first wall class of the Fourier-marked plane cubic -/

public section
noncomputable section

namespace DegreeNine

open PowerSeries MvPolynomial FormalNeighborhoods Matrix
open scoped Matrix

/-- Two models of the same plane equation in the Fourier marking have the same first wall. -/
theorem first_wall_of_lifted_coordinates (τ : UpperHalfPlane) {w w' : Walls} {μ μ' : ℝ}
    (y y' : Fin 3 → Series) (ey : ∀ i, Entire (y i)) (ey' : ∀ i, Entire (y' i))
    (py : ∀ i, PeriodicSeries (y i)) (py' : ∀ i, PeriodicSeries (y' i))
    (hy : ∀ i z, coeff 0 (y i) z = coordinates τ τ.im_pos z i)
    (hy' : ∀ i z, coeff 0 (y' i) z = coordinates τ τ.im_pos z i)
    (he : aeval y (planeEquation τ) = PowerSeries.X)
    (he' : aeval y' (planeEquation τ) = PowerSeries.X)
    (hI : ∀ p : PlanePolynomial, p.IsHomogeneous 3 → IsPoleNumerator (d := data τ τ.im_pos) w μ 1 (aeval y p))
    (hI' : ∀ p : PlanePolynomial, p.IsHomogeneous 3 → IsPoleNumerator (d := data τ τ.im_pos) w' μ' 1 (aeval y' p)) :
    w 1 = w' 1 := by
  let d := data τ τ.im_pos
  let M := planeChange τ
  let f (z : Fin 3 → Series) := M.map (algebraMap ℂ Series) *ᵥ z
  have hf (z : Fin 3 → Series) (i : Fin 3) : f z i = aeval z (linearSubst M (MvPolynomial.X i)) := by
    rw [aeval_linearSubst, aeval_X]
  have eF (z : Fin 3 → Series) (ez : ∀ i, Entire (z i)) (i : Fin 3) : Entire (f z i) := by
    rw [hf]
    exact Entire.aeval_polynomial z ez _
  have pF (z : Fin 3 → Series) (pz : ∀ i, PeriodicSeries (z i)) (i : Fin 3) : PeriodicSeries (f z i) := by
    rw [hf]
    exact PeriodicSeries.aeval_polynomial z pz _
  have hF (u : Fin 3 → Series) (hu : ∀ i z, coeff 0 (u i) z = coordinates τ τ.im_pos z i) (i : Fin 3) :
      coeff 0 (f u i) = CubicPresentation.coordinates τ i := by
    funext z
    let e : Series →+* ℂ := (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z).comp PowerSeries.constantCoeff
    rw [coeff_zero_eq_constantCoeff_apply]
    change e (f u i) = _
    have h : (fun j ↦ e (u j)) = coordinates τ τ.im_pos z := by
      funext j
      change constantCoeff (u j) z = _
      rw [← coeff_zero_eq_constantCoeff_apply, hu]
    have he (a : ℂ) : e (algebraMap ℂ Series a) = a := rfl
    simp only [f, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, he]
    change (M *ᵥ (fun j ↦ e (u j))) i = _
    rw [h]
    exact congrFun (planeChange_mulVec_coordinates τ z) i
  have hEval (u : Fin 3 → Series) : aeval (f u) (CubicPresentation.equation τ) = aeval u (planeEquation τ) :=
    (aeval_linearSubst M u _).symm
  have hN (u : Fin 3 → Series) {v : Walls} {ν : ℝ}
      (h : ∀ p : PlanePolynomial, p.IsHomogeneous 3 → IsPoleNumerator (d := d) v ν 1 (aeval u p))
      (i : Fin 3) : IsPoleNumerator (d := d) v ν 1 (f u i ^ 3) := by
    have hY : f u i ^ 3 = aeval (f u) (MvPolynomial.X i ^ 3 : PlanePolynomial) := by simp
    rw [hY, ← aeval_linearSubst]
    exact h _ ((by simpa using (isHomogeneous_X (R := ℂ) i).pow 3 :
      (MvPolynomial.X i ^ 3 : PlanePolynomial).IsHomogeneous 3).linearSubst M)
  have hR (z : ℂ) : d.factor (0, 1) z = (CubicPresentation.thetaMultiplier τ).val z ^ 3 :=
    (CubicPresentation.thetaMultiplier_cube τ z).symm
  obtain ⟨a, ha⟩ := CubicPresentation.first_base_coboundary_of_cubic_lifts τ rfl hR
    (f y) (f y') (eF y ey) (eF y' ey') (pF y py) (pF y' py') (hF y hy) (hF y' hy')
    ((hEval y).trans he) ((hEval y').trans he') (hN y hI) (hN y' hI')
  exact first_wall_of_base_coboundary a.property.1 a.property.2 ha

end DegreeNine
