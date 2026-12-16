module

public import FormalNeighborhoods.DegreeNine.Plane.Unseeded
import TauCeti.Analysis.Complex.Theta.Vanishing

/-! # The first wall of a lifted cubic cannot vanish -/
public section
noncomputable section

namespace DegreeNine

open PowerSeries MvPolynomial
open Filter Set
open scoped Topology

private theorem coeff_one_pole_deck_of_first_zero (τ : UpperHalfPlane) (w : Walls)
    (hw : w 1 = 0) {U : Series} (hU : Numerator τ w 1 U) :
    ∀ z, coeff 1 U (z + τ) = coeff 1 U z := by
  let d := data τ τ.im_pos
  open FormalNeighborhoods WallConstantTerm in
  have he (j : ℕ) (hj : j < 2) : w j = (0 : Walls) j := by
    have hh : j = 0 ∨ j = 1 := by omega
    rcases hh with rfl | rfl
    · funext i
      exact Fin.elim0 i
    · exact hw
  open FormalNeighborhoods WallConstantTerm in
  have h := poleStandardStep_agree (d := d) (k := 0) he (slopes 1) 1 U 1 (by decide)
  have heq := (jet_eq_jet_iff.mp (hU.2 1)) 1 (by decide)
  rw [step_eq τ τ.im_pos] at heq
  rw [heq] at h
  open FormalNeighborhoods WallConstantTerm in
  have h0 (ss : List ℚ) : poleStandardStep (0 : FormalNeighborhoods.Walls d) ss 1 U = deckNumerator d 1 U := by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      rw [poleStandardStep_cons, ih]
      have hwall : FormalNeighborhoods.wall (0 : FormalNeighborhoods.Walls d) s = 0 := by
        ext j z
        simp only [FormalNeighborhoods.wall, coeff_mk, FormalNeighborhoods.Walls.entry, map_zero]
        split_ifs <;> simp
      rw [hwall]
      exact zero_flow poleDerivative poleDerivative_zero 1 _
  rw [h0] at h
  intro z
  have hh := congrFun h z
  rw [coeff_mk] at hh
  have hz : d.factor (0, 1) z ≠ 0 := TauCeti.thetaFactor_ne_zero _ _ _
  simpa only [pow_one, mul_inv_cancel₀ hz, one_mul] using hh.symm

private theorem plane_theta_ne_zero (τ : UpperHalfPlane) (i : Fin 3) :
    (theta τ τ.im_pos i).val ≠ 0 := by
  intro h
  have h' : theta τ τ.im_pos i = 0 := Subtype.ext h
  unfold theta at h'
  exact smul_ne_zero (Function.Periodic.qParam_ne_zero _) (Module.Basis.ne_zero _ i) h'

private theorem first_coordinate_zero_of_cube (τ : UpperHalfPlane) (U : Series)
    (hU : Regular U) (i : Fin 3)
    (hU₀ : ∀ z, coeff 0 U z = coordinates τ τ.im_pos z i)
    (hU₁ : ∀ z : ℂ, coeff (R := ℂ → ℂ) 1 (U^3) (z+τ) = coeff (R := ℂ → ℂ) 1 (U^3) z) :
    coeff 1 U = 0 := by
  let f := (theta τ τ.im_pos i).val
  let g := coeff 1 U
  have h₀ : constantCoeff U = f := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact funext hU₀
  let L : ℂ → ℂ := (FormalNeighborhoods.CubicPresentation.thetaMultiplier τ).val
  have hL (z : ℂ) : f (z+τ) = L z * f z := by
    have he := TauCeti.add_eq_thetaFactor_mul_of_mem_thetaSections (theta τ τ.im_pos i).property 0 1 z
    simpa [f, L, FormalNeighborhoods.CubicPresentation.thetaMultiplier] using he
  have hpow : coeff 1 (U^3) = (3 : ℂ → ℂ) * f^2 * g := by
    rw [pow_succ, pow_two, coeff_one_mul, coeff_one_mul, map_mul, h₀]
    change (g*f+g*f)*f + g*(f*f) = _
    ring
  have hreg := (regular_iff U).1 hU
  have hg (z : ℂ) : f z ^ 2 * (L z ^ 2 * g (z+τ)) = f z ^ 2 * g z := by
    have h := hU₁ z
    rw [hpow] at h
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply, hL, mul_pow] at h
    linear_combination h / 3
  have hG : (fun z ↦ L z ^ 2 * g (z+τ)) = g := by
    have hn := plane_theta_ne_zero τ i
    have he : ∃ z, f z ≠ 0 := by
      by_contra! hh
      exact hn (funext hh)
    obtain ⟨z, hz⟩ := he
    have hf := (TauCeti.mem_thetaSections_iff.mp (theta τ τ.im_pos i).property).1
    have hne : ∀ᶠ u in 𝓝 z, f u ≠ 0 := hf.continuous.continuousAt.eventually_ne hz
    have e₁ : AnalyticOnNhd ℂ (fun u ↦ L u ^ 2 * g (u+τ)) univ := by
      intro u _
      have hL' := (FormalNeighborhoods.CubicPresentation.thetaMultiplier τ).property.1.analyticAt u
      have hShift : AnalyticAt ℂ (fun w : ℂ ↦ w+(τ : ℂ)) u := analyticAt_id.add analyticAt_const
      exact (hL'.pow 2).mul ((hreg.1 1 (u+τ)).comp (g := g) (f := fun w : ℂ ↦ w+(τ : ℂ)) hShift)
    apply e₁.eq_of_eventuallyEq (fun u _ ↦ hreg.1 1 u)
    exact hne.mono fun u hu ↦ mul_left_cancel₀ (pow_ne_zero _ hu) (hg u)
  have hneg : g ∈ TauCeti.thetaSections 6 (-(τ : ℂ)) 0 0 := by
    apply TauCeti.mem_thetaSections_iff.mpr
    refine ⟨(hU 1).1, ?_, ?_⟩
    · simpa using (hU 1).2
    · intro z
      have hh := congrFun hG (z - τ)
      rw [sub_add_cancel] at hh
      rw [← sub_eq_add_neg, ← hh]
      congr 1
      change TauCeti.thetaFactor 3 τ 0 0 0 1 (z-(τ : ℂ)) ^ 2 = _
      rw [TauCeti.thetaFactor_zero_one, ← Complex.exp_natCast_mul]
      congr 1
      norm_num
      ring
  rw [TauCeti.thetaSections_eq_bot_of_im_nonpos 6 (by decide) _ (by simpa using τ.im_pos.le) 0 0,
    Submodule.mem_bot] at hneg
  exact hneg

private theorem coeff_one_aeval_zero {y : Fin 3 → Series} (hy : ∀ i, coeff 1 (y i) = 0)
    (p : PlanePolynomial) : coeff 1 (aeval y p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [PowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [coeff_one_mul, hp, hy i]

/-- Every lifted plane model has a nonzero first row of wall coefficients. -/
theorem first_wall_ne_zero_of_planeModel (τ : UpperHalfPlane) {w : Walls}
    (C : PlaneModel τ τ.im_pos w) : w 1 ≠ 0 := by
  intro hw
  have hy (i : Fin 3) : coeff 1 (C.y i) = 0 := by
    have hp : (MvPolynomial.X i ^ 3 : PlanePolynomial).IsHomogeneous (3*1) := by
      simpa using (MvPolynomial.isHomogeneous_X (R := ℂ) i).pow 3
    have hN := (C.poles 1).mapsTo hp
    have hN' : Numerator τ w 1 (C.y i^3) := by
      simpa only [Set.mem_ofPred_eq, map_pow, aeval_X] using hN
    exact first_coordinate_zero_of_cube τ (C.y i) (C.regular i) i (C.boundary i)
      (coeff_one_pole_deck_of_first_zero τ w hw hN')
  have h := coeff_one_aeval_zero hy C.F
  rw [C.normal, coeff_one_X] at h
  exact one_ne_zero h

end DegreeNine
