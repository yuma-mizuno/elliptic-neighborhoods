module

public import FormalNeighborhoods.DegreeNine.Plane.Unseeded
public import FormalNeighborhoods.Theta.Cubic.FirstOrder
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # The first wall class is intrinsic to the lifted plane equation -/
public section
noncomputable section

namespace FormalNeighborhoods.CubicPresentation

open PowerSeries WallConstantTerm
open Filter Set
open scoped Matrix Topology

private theorem coord_ne_zero (τ : UpperHalfPlane) (i : Fin 3) : coordinates τ i ≠ 0 := by
  intro hi
  have he : sectionAt τ i = 0 := Subtype.ext hi
  rw [← DegreeNine.weierstrassBasis_apply] at he
  exact Module.Basis.ne_zero _ i he

private theorem coeff_one_cube (U : Series) :
    coeff 1 (U^3) = (3 : ℂ → ℂ) * (coeff 0 U)^2 * coeff 1 U := by
  norm_num only [coeff_one_pow, Nat.reduceSub, Nat.cast_ofNat, ← coeff_zero_eq_constantCoeff_apply]
  ring

private theorem cancel_analytic_square {f g h : ℂ → ℂ} (ef : Differentiable ℂ f) (hf : f ≠ 0)
    (eg : AnalyticOnNhd ℂ g univ) (eh : AnalyticOnNhd ℂ h univ)
    (e : ∀ z, f z ^ 2 * g z = f z ^ 2 * h z) : g = h := by
  have hex : ∃ z, f z ≠ 0 := by
    by_contra! hh
    exact hf (funext hh)
  obtain ⟨z, hz⟩ := hex
  apply eg.eq_of_eventuallyEq eh
  exact (ef.continuous.continuousAt.eventually_ne hz).mono fun u hu ↦
    mul_left_cancel₀ (pow_ne_zero _ hu) (e u)

private theorem standard_first_cubic {τ : UpperHalfPlane} {d : Data} (hτ : d.τ = τ)
    {w : Walls d} {μ : ℝ} (hR : ∀ z, d.factor (0,1) z = (thetaMultiplier τ).val z ^ 3)
    {U : Series} {i : Fin 3} (eU : Entire U) (hU₀ : coeff 0 U = coordinates τ i)
    (hU : IsPoleNumerator w μ 1 (U^3)) :
    ∀ z, d.factor (0,1) z * coeff 1 U (z+τ) +
        coeff 1 (standardChart w μ).Z z * deriv (coordinates τ i) (z+τ) =
      (thetaMultiplier τ).val z * coeff 1 U z +
        (coeff 1 (standardChart w μ).R z / (3 * (thetaMultiplier τ).val z ^ 2)) * coordinates τ i z := by
  let S := standardChart w μ
  let x := coordinates τ i
  let γ := (thetaMultiplier τ).val
  let c := fun z ↦ coeff 1 S.R z / (3 * γ z ^ 2)
  have eγ := (thetaMultiplier τ).property.1
  have nz (z : ℂ) : γ z ≠ 0 := TauCeti.thetaFactor_ne_zero _ _ _
  have hx := (cylinderBoundary τ i).property.1
  have eS := standardChart_regular w μ
  have h0 : coeff 0 (S.act U) = γ * x := by
    funext z
    rw [ChartMap.act, Series.coeff_zero_pull, (standardChart_leading w μ).1, hτ, hU₀]
    exact boundary_shift τ i z
  have h1 (z : ℂ) : coeff 1 (S.act U) z =
      d.factor (0,1) z * coeff 1 U (z+τ) + coeff 1 S.Z z * deriv x (z+τ) := by
    rw [ChartMap.act_first, (standardChart_leading w μ).1, (standardChart_leading w μ).2, hτ, hU₀]
    ring
  have hpow : (S.act U)^3 = S.R * U^3 := by
    have eU₂ := eU.mul eU
    have he := hU.act_eq
    rw [pow_one] at he
    rw [pow_succ U 2, S.act_mul (by simpa only [pow_two] using eU₂) eU,
      pow_two U, S.act_mul eU eU] at he
    simpa only [pow_succ _ 2, pow_two] using he
  have eq : coeff 1 (S.act U) = fun z ↦ γ z * coeff 1 U z + c z * x z := by
    apply cancel_analytic_square (f := x) hx (coord_ne_zero τ i)
      (fun z _ ↦ S.act_entire eS.1 eS.2.1 eU 1 z)
    · intro z _
      have ec : AnalyticAt ℂ c z :=
        (eS.2.1 1 z).div (analyticAt_const.mul ((eγ.analyticAt z).pow 2))
          (mul_ne_zero (by norm_num) (pow_ne_zero _ (nz z)))
      exact ((eγ.analyticAt z).mul (eU 1 z)).add (ec.mul (hx.analyticAt z))
    · intro z
      have hh := congrFun (congrArg (coeff (R := ℂ → ℂ) 1) hpow) z
      have hSR : coeff 0 S.R = d.factor (0,1) := (standardChart_leading w μ).2
      simp only [coeff_one_mul, coeff_one_cube, ← coeff_zero_eq_constantCoeff_apply, map_pow,
        h0, hU₀, hSR, hR, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply] at hh
      change x z ^ 2 * coeff 1 (S.act U) z = x z ^ 2 * (γ z * coeff 1 U z + c z * x z)
      have hn : (3 : ℂ) * γ z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (nz z))
      apply mul_left_cancel₀ hn
      dsimp only [c]
      field_simp [nz z]
      linear_combination hh
  intro z
  exact (h1 z).symm.trans (congrFun eq z)

private theorem boundary_shift_deriv (τ : UpperHalfPlane) (i : Fin 3) (z : ℂ) :
    deriv (coordinates τ i) (z+τ) =
      (thetaMultiplier τ).val z * deriv (coordinates τ i) z +
      deriv (thetaMultiplier τ).val z * coordinates τ i z := by
  have hx : Differentiable ℂ (coordinates τ i) := (cylinderBoundary τ i).property.1
  have hγ := (thetaMultiplier τ).property.1
  have h := funext (boundary_shift τ i)
  have he := congrFun (congrArg deriv h) z
  change deriv (fun w : ℂ ↦ coordinates τ i (w+τ)) z =
    deriv ((thetaMultiplier τ).val * coordinates τ i) z at he
  rw [deriv_comp_add_const, deriv_mul (hγ z) (hx z)] at he
  simpa only [mul_comm, add_comm] using he

private theorem boundaryFrame_independent (τ : UpperHalfPlane) (ν : TransverseField τ)
    (z A B : ℂ) (h : ∀ i, A * deriv (coordinates τ i) z + B * coordinates τ i z = 0) : A = 0 := by
  let ez : CylinderFunctions →+* ℂ := (Pi.evalRingHom _ z).comp cylinderFunctions.val.toRingHom
  let P := (boundaryFrame τ ν).map ez
  have hp : P.det = 1 := by
    change (ez.mapMatrix (boundaryFrame τ ν)).det = 1
    rw [← RingHom.map_det, boundaryFrame_det, map_one]
  have hv : P *ᵥ ![B,A,0] = 0 := by
    funext i
    have hm₀ : P i 0 = coordinates τ i z := rfl
    have hm₁ : P i 1 = deriv (coordinates τ i) z := rfl
    have h₀ : (![B,A,0] : Fin 3 → ℂ) 0 = B := rfl
    have h₁ : (![B,A,0] : Fin 3 → ℂ) 1 = A := rfl
    have h₂ : (![B,A,0] : Fin 3 → ℂ) 2 = 0 := rfl
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h₀, h₁, h₂,
      hm₀, hm₁, mul_zero, add_zero, Pi.zero_apply]
    simpa only [mul_comm, add_comm] using h i
  have hu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (hp ▸ isUnit_one)
  have he := (Matrix.mulVec_injective_of_isUnit hu :
      Function.Injective P.mulVec) (hv.trans (Matrix.mulVec_zero _).symm)
  exact congrFun he 1

/-- Two lifts with the same cubic equation and boundary give cohomologous first base coefficients. -/
theorem first_base_coboundary_of_cubic_lifts (τ : UpperHalfPlane) {d : Data} (hτ : d.τ = τ)
    (hR : ∀ z, d.factor (0,1) z = (thetaMultiplier τ).val z ^ 3)
    {w w' : Walls d} {μ μ' : ℝ}
    (y y' : Fin 3 → Series) (ey : ∀ i, Entire (y i)) (ey' : ∀ i, Entire (y' i))
    (py : ∀ i, PeriodicSeries (y i)) (py' : ∀ i, PeriodicSeries (y' i))
    (hy : ∀ i, coeff 0 (y i) = coordinates τ i) (hy' : ∀ i, coeff 0 (y' i) = coordinates τ i)
    (he : MvPolynomial.aeval y (equation τ) = X) (he' : MvPolynomial.aeval y' (equation τ) = X)
    (hI : ∀ i, IsPoleNumerator w μ 1 (y i ^ 3)) (hI' : ∀ i, IsPoleNumerator w' μ' 1 (y' i ^ 3)) :
    ∃ a : CylinderFunctions, ∀ z,
      coeff 1 (standardChart w μ).Z z - coeff 1 (standardChart w' μ').Z z =
        a.val z - d.factor (0,1) z * a.val (z+τ) := by
  let ν := firstField τ y ey py hy he
  let ν' := firstField τ y' ey' py' hy' he'
  obtain ⟨a, b, hab⟩ := transverse_sub τ ν ν'
  have ha (i : Fin 3) (z : ℂ) : coeff 1 (y i) z - coeff 1 (y' i) z =
      a.val z * deriv (coordinates τ i) z + b.val z * coordinates τ i z :=
    congrFun (congrArg Subtype.val (hab i)) z
  refine ⟨a, fun z ↦ ?_⟩
  let γ := (thetaMultiplier τ).val
  let ρ := d.factor (0,1) z
  let A := coeff 1 (standardChart w μ).Z z - coeff 1 (standardChart w' μ').Z z
  let C := (coeff 1 (standardChart w μ).R z - coeff 1 (standardChart w' μ').R z) / (3 * γ z ^ 2)
  have hco (i : Fin 3) :
      ρ * (coeff 1 (y i) (z+τ) - coeff 1 (y' i) (z+τ)) + A * deriv (coordinates τ i) (z+τ) =
        γ z * (coeff 1 (y i) z - coeff 1 (y' i) z) + C * coordinates τ i z := by
    have h := standard_first_cubic hτ hR (ey i) (hy i) (hI i) z
    have h' := standard_first_cubic hτ hR (ey' i) (hy' i) (hI' i) z
    dsimp only [ρ, A, C, γ]
    rw [sub_div]
    linear_combination h - h'
  have hz : (A + ρ * a.val (z+τ) - a.val z) * γ z = 0 := by
    apply boundaryFrame_independent τ ν z _ ((A + ρ * a.val (z+τ)) * deriv γ z +
      (ρ * b.val (z+τ) - b.val z) * γ z - C)
    intro i
    have h := hco i
    rw [ha, ha, boundary_shift_deriv, boundary_shift] at h
    change _ = _ at h
    linear_combination h
  have hγ : γ z ≠ 0 := TauCeti.thetaFactor_ne_zero _ _ _
  have hh := (mul_eq_zero.mp hz).resolve_right hγ
  change A = a.val z - ρ * a.val (z+τ)
  linear_combination hh

end FormalNeighborhoods.CubicPresentation

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

private theorem poleStandardStep_zero_walls (d : Data) (ss : List ℚ) (a : ℕ) (U : Series) :
    poleStandardStep (0 : Walls d) ss a U = deckNumerator d a U := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [poleStandardStep_cons, ih]
    have hwall : wall (0 : Walls d) s = 0 := by
      ext j z
      simp only [wall, coeff_mk, Walls.entry, map_zero]
      split_ifs <;> simp
    rw [hwall]
    exact zero_flow poleDerivative poleDerivative_zero a _

private theorem standardChart_zero_base_first (d : Data) (μ : ℝ) :
    coeff 1 (standardChart (0 : Walls d) μ).Z = 0 := by
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ 1
  rw [(standardChart_agree (0 : Walls d) hs).1 1 (by decide)]
  change coeff 1 (poleStandardStep (0 : Walls d) ss 0 Series.base) = 0
  rw [poleStandardStep_zero_walls]
  funext z
  simp [Series.base]

private theorem first_base_wallDegree {d : Data} (h : Walls d) {μ : ℝ} {ss : List ℚ}
    (hs : IsSlopeList d μ 1 ss) (z : ℂ) :
    kappa * coeff 1 (standardChart h μ).Z z = wallDegree h 1 ss z := by
  have hp (j : ℕ) (hj : j < 1) : h j = (0 : Walls d) j := by
    have hh : j = 0 := by omega
    subst j
    funext i
    exact Fin.elim0 (by simpa using i)
  have he := standardChart_wall_update (k := 0) Nat.zero_lt_one hp hs z
  rw [standardChart_zero_base_first] at he
  simp only [Pi.zero_apply, sub_zero, Nat.cast_one, sub_zero, one_div] at he
  have hk : kappa ≠ 0 := by
    unfold kappa
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [he, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]

/-- The order-one part of the wall row is invariant under a periodic change of the first base jet. -/
theorem first_wall_of_base_coboundary {d : Data} {h h' : Walls d} {μ μ' : ℝ} {a : ℂ → ℂ}
    (ea : Differentiable ℂ a) (pa : Function.Periodic a 1) (he : ∀ z,
      coeff 1 (standardChart h μ).Z z - coeff 1 (standardChart h' μ').Z z =
        a z - d.factor (0,1) z * a (z+d.τ)) : h 1 = h' 1 := by
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ 1
  obtain ⟨ss', hs'⟩ := exists_isSlopeList d μ' 1
  have e (z : ℂ) : wallDegree h 1 ss z - wallDegree h' 1 ss' z =
      (kappa * a z) - d.factor (0,1) z ^ 1 * (kappa * a (z + d.τ)) := by
    rw [← first_base_wallDegree h hs, ← first_base_wallDegree h' hs', ← mul_sub, he, pow_one]
    ring
  have hp (f : ThetaPiece d 1) : wallValue h 1 f = wallValue h' 1 f := by
    have hi := negativeDeck_pairing d 1 (ea.const_mul kappa)
      (fun z ↦ congrArg (kappa * ·) (pa z)) f
    simp_rw [← e, sub_mul] at hi
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_theta_mul _ (wallDegree_differentiable h 1 ss).continuous f)
      (intervalIntegrable_theta_mul _ (wallDegree_differentiable h' 1 ss').continuous f),
      wallDegree_pairing h Nat.zero_lt_one hs, wallDegree_pairing h' Nat.zero_lt_one hs'] at hi
    exact sub_eq_zero.mp hi
  funext i
  have hi := hp (TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn Nat.one_pos) d.hτ 0 0 i)
  have eVal (w : Walls d) :
      wallValue w 1 = wallValue (Pi.single 1 (w 1)) 1 := by simp [wallValue]
  rw [eVal h, eVal h', wallValue_single Nat.one_pos, wallValue_single Nat.one_pos] at hi
  exact (div_left_inj₀ (show wallGaussian d 1 i ≠ 0 from Complex.exp_ne_zero _)).mp hi

end FormalNeighborhoods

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
