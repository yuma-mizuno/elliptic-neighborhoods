module

public import FormalNeighborhoods.DegreeNine.Plane.First.Class
public import FormalNeighborhoods.DegreeNine.Plane.First.Wall
public import FormalNeighborhoods.DegreeNine.Plane.Symmetry
public import FormalNeighborhoods.DegreeNine.Wall.TauThird

/-! # The two symmetries of the first wall of the cubic -/
public section
noncomputable section

namespace DegreeNine

open PowerSeries MvPolynomial FormalNeighborhoods Matrix
open scoped Matrix

private theorem poleNumerator_cubic_of_planeModel (τ : UpperHalfPlane) {w : Walls}
    (P : PlaneModel τ τ.im_pos w) (p : PlanePolynomial) (hp : p.IsHomogeneous 3) :
    IsPoleNumerator (d := data τ τ.im_pos) w slopeCut 1 (aeval P.y p) :=
  (numerator_iff τ τ.im_pos w 1 _).1 ((P.poles 1).mapsTo hp)

private theorem first_row_of_symmetry (τ : UpperHalfPlane) {w w' : Walls} {μ : ℝ}
    (P : PlaneModel τ τ.im_pos w) (hP : P.F = planeEquation τ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : IsUnit M.det) (t : ℂ) (γ : ℂ → ℂ)
    (eγ : Differentiable ℂ γ) (pγ : Function.Periodic γ 1) (nγ : ∀ z, γ z ≠ 0)
    (hC : ∀ z, M *ᵥ coordinates τ τ.im_pos z = γ z • coordinates τ τ.im_pos (z+t))
    (hEq : linearSubst M (planeEquation τ) = planeEquation τ)
    (hAct : ∀ {U : Series}, IsPoleNumerator (d := data τ τ.im_pos) w slopeCut 1 U →
      IsPoleNumerator (d := data τ τ.im_pos) w' μ 1
        (PowerSeries.C γ ^ 3 * affineNormalPull t ((γ^3)⁻¹) U)) : w 1 = w' 1 := by
  let T := affineNormalPull t ((γ^3)⁻¹)
  let N := M⁻¹
  let J := fun i ↦ PowerSeries.C γ * T (P.y i)
  let Y := N.map (algebraMap ℂ Series) *ᵥ J
  have eJ (i : Fin 3) : Entire (J i) := by
    intro j z
    have hc : coeff j (J i) = fun v ↦ γ v * ((γ v ^ 3)⁻¹) ^ j * coeff j (P.y i) (v+t) := by
      funext v
      simp only [J, T, PowerSeries.coeff_C_mul, Pi.mul_apply, affineNormalPull_coeff, Pi.inv_apply, Pi.pow_apply, mul_assoc]
    rw [hc]
    have er : AnalyticAt ℂ (fun v ↦ (γ v ^ 3)⁻¹) z :=
      ((eγ.analyticAt z).pow 3).inv (pow_ne_zero _ (nγ z))
    have et : AnalyticAt ℂ (fun v : ℂ ↦ v+t) z := analyticAt_id.add analyticAt_const
    have eP := ((P.regular i j).1.analyticAt (z+t)).comp (f := fun v : ℂ ↦ v+t) et
    exact ((eγ.analyticAt z).mul (er.pow j)).mul eP
  have pJ (i : Fin 3) : PeriodicSeries (J i) := by
    intro j z
    simp only [J, T, PowerSeries.coeff_C_mul, Pi.mul_apply, affineNormalPull_coeff, Pi.inv_apply, Pi.pow_apply,
      add_right_comm z 1 t, pγ z, (P.regular i j).2 (z+t)]
  have hY (i : Fin 3) : Y i = aeval J (linearSubst N (MvPolynomial.X i)) := by
    rw [aeval_linearSubst, aeval_X]
  have eY (i : Fin 3) : Entire (Y i) := by rw [hY]; exact Entire.aeval_polynomial J eJ _
  have pY (i : Fin 3) : PeriodicSeries (Y i) := by rw [hY]; exact PeriodicSeries.aeval_polynomial J pJ _
  have hB (i : Fin 3) (z : ℂ) : coeff 0 (Y i) z = coordinates τ τ.im_pos z i := by
    let e : Series →+* ℂ := (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z).comp PowerSeries.constantCoeff
    have he (c : ℂ) : e (algebraMap ℂ Series c) = c := rfl
    have hJ : (fun j ↦ e (J j)) = M *ᵥ coordinates τ τ.im_pos z := by
      rw [hC]
      funext j
      change constantCoeff (J j) z = _
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp only [J, T, PowerSeries.coeff_C_mul, Pi.mul_apply, affineNormalPull_coeff, pow_zero, one_mul, P.boundary,
        Pi.smul_apply, smul_eq_mul]
    rw [coeff_zero_eq_constantCoeff_apply]
    change e (Y i) = _
    simp only [Y, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, he]
    change (N *ᵥ (fun j ↦ e (J j))) i = _
    rw [hJ, mulVec_mulVec, Matrix.nonsing_inv_mul M hM, one_mulVec]
  have hEval (p : PlanePolynomial) (hp : p.IsHomogeneous 3) :
      aeval Y p = PowerSeries.C γ ^ 3 * T (aeval P.y (linearSubst N p)) := by
    rw [← aeval_linearSubst]
    change aeval (fun i ↦ PowerSeries.C γ * T (P.y i)) (linearSubst N p) = _
    rw [aeval_mul_common (hp.linearSubst N)]
    congr 1
    exact (DFunLike.congr_fun (MvPolynomial.comp_aeval P.y T) (linearSubst N p)).symm
  have hN : linearSubst N (planeEquation τ) = planeEquation τ := by
    calc
      _ = linearSubst N (linearSubst M (planeEquation τ)) := by rw [hEq]
      _ = _ := by
        rw [← linearSubst_mul_apply, Matrix.mul_nonsing_inv M hM, linearSubst_one, AlgHom.id_apply]
  have hE : aeval Y (planeEquation τ) = PowerSeries.X := by
    rw [hEval _ (planeEquation_cubic τ), hN, ← hP, P.normal, affineNormalPull_X, ← mul_assoc, ← map_pow,
      ← map_mul]
    have hh : γ ^ 3 * (γ ^ 3)⁻¹ = 1 := by
      funext z
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, Pi.one_apply, mul_inv_cancel₀ (pow_ne_zero _ (nγ z))]
    rw [hh, map_one, one_mul]
  have hI (p : PlanePolynomial) (hp : p.IsHomogeneous 3) :
      IsPoleNumerator (d := data τ τ.im_pos) w' μ 1 (aeval Y p) := by
    rw [hEval p hp]
    exact hAct (poleNumerator_cubic_of_planeModel τ P _ (hp.linearSubst N))
  exact first_wall_of_lifted_coordinates τ P.y Y
    (fun i ↦ ((regular_iff _).1 (P.regular i)).1) eY
    (fun i ↦ ((regular_iff _).1 (P.regular i)).2) pY P.boundary hB
    (hP ▸ P.normal) hE (poleNumerator_cubic_of_planeModel τ P) hI

/-- The first row is fixed by the real third-period action. -/
theorem first_row_shiftOne (τ : UpperHalfPlane) {w : Walls} (P : PlaneModel τ τ.im_pos w)
    (hP : P.F = planeEquation τ) : w 1 = firstThirdRows w 1 := by
  have hM : IsUnit planeShiftOne.det := by
    rw [planeShiftOne, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.exp_ne_zero _)
  apply first_row_of_symmetry τ P hP planeShiftOne hM (1/3) 1 (differentiable_const _)
    (fun _ ↦ rfl) (fun _ ↦ one_ne_zero) (fun z ↦ by simpa using planeShiftOne_coordinates τ z)
    (planeEquation_shiftOne τ)
  intro U hU
  have he := numerator_affineNormalPull_one_third ((numerator_iff τ τ.im_pos w 1 _).2 hU)
  simpa only [one_pow, map_one, one_mul, inv_one] using (numerator_iff τ τ.im_pos (firstThirdRows w) 1 _).1 he

/-- The first row is fixed by the imaginary third-period action. -/
theorem first_row_shiftTau (τ : UpperHalfPlane) {w : Walls} (P : PlaneModel τ τ.im_pos w)
    (hP : P.F = planeEquation τ) : w 1 = secondThirdRows w 1 := by
  have hM : IsUnit planeShiftTau.det := by
    have hD : planeShiftTau.det = 1 := by
      rw [Matrix.det_fin_three]
      norm_num [planeShiftTau]
    rw [hD]
    exact isUnit_one
  have dγ : Differentiable ℂ (tauThirdGauge τ) := by unfold tauThirdGauge; fun_prop
  apply first_row_of_symmetry τ P hP planeShiftTau hM ((τ:ℂ)/3) (tauThirdGauge τ)
    dγ (tauThirdGauge_periodic τ) (fun _ ↦ Complex.exp_ne_zero _)
    (planeShiftTau_coordinates τ) (planeEquation_shiftTau τ)
  intro U hU
  exact poleNumerator_affineNormalPull_tau_third hU


/-- The two third-period symmetries leave just the line spanned by the seed. -/
theorem first_row_eq_seed_mul (τ : UpperHalfPlane) {w : Walls} (P : PlaneModel τ τ.im_pos w)
    (hP : P.F = planeEquation τ) : w 1 = w 1 0 • seed := by
  have hA := first_row_shiftOne τ P hP
  have hB := first_row_shiftTau τ P hP
  have h3 : w 1 3 = w 1 0 := by
    have h := congrFun hB (3 : Fin (9*1))
    rw [secondThirdRows_apply] at h
    change w 1 3 = atIndex (w 1) ((0 : ℕ) : ℤ) at h
    rw [atIndex_nat_lt (w 1) (by decide : (0 : ℕ) < 9*1)] at h
    exact h
  have h6 : w 1 6 = w 1 0 := by
    have h := congrFun hB (6 : Fin (9*1))
    rw [secondThirdRows_apply] at h
    change w 1 6 = atIndex (w 1) ((3 : ℕ) : ℤ) at h
    rw [atIndex_nat_lt (w 1) (by decide : (3 : ℕ) < 9*1)] at h
    exact h.trans h3
  funext i
  by_cases hi : 3 ∣ i.val
  · simp only [seed, Pi.smul_apply, smul_eq_mul, ite_eq_left hi, mul_one]
    have hi' : i.val = 0 ∨ i.val = 3 ∨ i.val = 6 := by have := i.isLt; omega
    rcases hi' with hi' | hi' | hi'
    · simp only [show i = 0 from Fin.ext hi']
    · simpa only [show i = 3 from Fin.ext hi'] using h3
    · simpa only [show i = 6 from Fin.ext hi'] using h6
  · simp only [seed, Pi.smul_apply, smul_eq_mul, ite_eq_right hi, mul_zero]
    exact firstThirdRows_support hA i hi

theorem first_entry_ne_zero_of_lifted_plane (τ : UpperHalfPlane) {w : Walls}
    (P : PlaneModel τ τ.im_pos w) (hP : P.F = planeEquation τ) : w 1 0 ≠ 0 := by
  intro h
  exact first_wall_ne_zero_of_planeModel τ P (by rw [first_row_eq_seed_mul τ P hP, h, zero_smul])

end DegreeNine
