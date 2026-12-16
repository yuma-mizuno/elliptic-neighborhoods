module

public import FormalNeighborhoods.Theta.Cubic.Transverse
public import FormalNeighborhoods.Theta.DiscreteInterpolation
import TauCeti.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Normed.Module.Connected

/-! # A holomorphic transverse field on the periodic cubic cylinder -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CubicPresentation

open EllipticPoleBasis Filter Function
open scoped Topology

private abbrev q := Function.Periodic.qParam 1

private theorem q_periodic : Periodic q (1 : ℂ) := by
  intro z
  simp [q, Function.Periodic.qParam, mul_add, Complex.exp_add]

private theorem q_nonzero (z : ℂ) : q z ≠ 0 := Function.Periodic.qParam_ne_zero z

private theorem q_deriv_nonzero (z : ℂ) : deriv q z ≠ 0 := by
  have h : HasDerivAt q ((2*Real.pi*Complex.I) * q z) z := by
    convert (((hasDerivAt_id z).const_mul (2*Real.pi*Complex.I)).cexp) using 1
    · funext w
      simp [q, Function.Periodic.qParam]
    · simp [q, Function.Periodic.qParam, mul_comm]
  rw [h.deriv]
  exact mul_ne_zero Complex.two_pi_I_ne_zero (q_nonzero z)

private abbrev punctured : Set ℂ := {0}ᶜ

private theorem punctured_connected : IsConnected punctured := by
  apply isConnected_compl_singleton_of_one_lt_rank (E := ℂ)
  rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
  norm_num

private def descend (a : CylinderFunctions) : ℂ → ℂ :=
  Function.Periodic.cuspFunction 1 a.val

private theorem descend_apply (a : CylinderFunctions) (z : ℂ) : descend a (q z) = a.val z :=
  Function.Periodic.eq_cuspFunction one_ne_zero a.property.2 z

private theorem descend_differentiable (a : CylinderFunctions) : DifferentiableOn ℂ (descend a) punctured := by
  intro z hz
  have hz' : z ≠ 0 := hz
  let w := Function.Periodic.invQParam 1 z
  have hw : q w = z := Function.Periodic.qParam_right_inv one_ne_zero hz'
  rw [← hw]
  exact (Function.Periodic.differentiableAt_cuspFunction one_ne_zero a.property.2
    (a.property.1.differentiableAt (x := w))).differentiableWithinAt

private theorem gradient₀_nonzero_at_theta_zero (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z = 0) :
    (gradient τ 0).val z ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := coordinate_zero_at_theta_zero τ hz
  rw [gradient_at, equation_pderiv_zero]
  simpa [h0, h1] using pow_ne_zero 2 h2

/-- Solve the Bézout equation on the cylinder by interpolating the reciprocal modulo θ¹². -/
theorem exists_cubic_cylinder_bezout (τ : UpperHalfPlane) :
    ∃ b c : CylinderFunctions, gradient τ 0 * b + thetaCylinder τ ^ 12 * c = 1 := by
  let Z : Set ℂ := {w ∈ punctured | descend (thetaCylinder τ) w = 0}
  have hΩ : IsOpen punctured := isClosed_singleton.isOpen_compl
  have ht := (descend_differentiable (thetaCylinder τ)).analyticOnNhd hΩ
  obtain ⟨w, hw⟩ := (thetaOne_eventually_ne_zero τ (pole τ)).exists
  have hfw : descend (thetaCylinder τ) (q w) ≠ 0 := by
    rw [descend_apply, show (thetaCylinder τ).val w = thetaOne τ w from congrFun (thetaCylinder_eq τ) w]
    exact hw
  have hfinite (K : Set ℂ) (hK : K ⊆ punctured) (hc : IsCompact K) : (Z ∩ K).Finite := by
    refine (ht.finite_setOf_mem_and_eq_zero_of_isCompact punctured_connected.isPreconnected
      (q_nonzero w) hfw hc hK).subset ?_
    exact fun z hz ↦ ⟨hz.2, hz.1.2⟩
  let A := descend (gradient τ 0)
  let r : ℂ → ℂ := fun z ↦ (A z)⁻¹
  obtain ⟨F, hF, hjet⟩ :=
    exists_holomorphic_discrete_interpolation (Ω := punctured) (S := Z) hΩ (fun z hz ↦ hz.1) hfinite r (fun _ ↦ 12)
  let b : CylinderFunctions := ⟨F ∘ q, fun z ↦
    ((hF.differentiableAt (hΩ.mem_nhds (q_nonzero z))).comp z
      (Function.Periodic.differentiable_qParam.differentiableAt)), q_periodic.comp F⟩
  let a := gradient τ 0
  let top : ℂ → ℂ := fun z ↦ 1 - a.val z * b.val z
  have ha (z : ℂ) := a.property.1.analyticAt z
  have hb (z : ℂ) := b.property.1.analyticAt z
  have htop : Differentiable ℂ top := differentiable_const _ |>.sub (a.property.1.mul b.property.1)
  let R : ℂ → ℂ := fun z ↦ top z / thetaOne τ z ^ 12
  have hR : Meromorphic R := fun z ↦
    (htop.analyticAt z).meromorphicAt.div ((thetaOne_analytic τ z).meromorphicAt.pow 12)
  have han (z : ℂ) (hz : thetaOne τ z ≠ 0) : AnalyticAt ℂ R z :=
    (htop.analyticAt z).div ((thetaOne_analytic τ z).pow 12) (pow_ne_zero _ hz)
  have hord (z : ℂ) (hz : thetaOne τ z = 0) : (0 : WithTop ℤ) ≤ meromorphicOrderAt R z := by
    have hzZ : q z ∈ Z := by
      refine ⟨q_nonzero z, ?_⟩
      rw [descend_apply, show (thetaCylinder τ).val z = thetaOne τ z from congrFun (thetaCylinder_eq τ) z, hz]
    have haz : a.val z ≠ 0 := gradient₀_nonzero_at_theta_zero τ hz
    have hAz : A (q z) ≠ 0 := by
      change descend (gradient τ 0) (q z) ≠ 0
      rw [descend_apply]
      exact haz
    have hFa : AnalyticAt ℂ F (q z) := hF.analyticOnNhd hΩ _ hzZ.1
    have hra : AnalyticAt ℂ r (q z) :=
      ((descend_differentiable (gradient τ 0)).analyticOnNhd hΩ _ hzZ.1).inv hAz
    have hJ : (12 : ℕ∞) ≤ analyticOrderAt (F-r) (q z) := by
      apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hFa.sub hra)).mpr
      intro k hk
      change iteratedDeriv k (fun w ↦ F w - r w) (q z) = 0
      rw [iteratedDeriv_fun_sub hFa.contDiffAt hra.contDiffAt, hjet _ hzZ _ hk, sub_self]
    have hq : AnalyticAt ℂ q z := (Function.Periodic.differentiable_qParam (h := 1)).analyticAt z
    have hcJ : (12 : ℕ∞) ≤ analyticOrderAt ((F-r) ∘ q) z := by
      rwa [analyticOrderAt_comp_of_deriv_ne_zero hq (q_deriv_nonzero z)]
    have heq : top =ᶠ[𝓝 z] (-a.val) * ((F-r) ∘ q) := by
      filter_upwards [a.property.1.continuous.continuousAt.eventually_ne haz] with x hx
      have hh : A (q x) = a.val x := descend_apply a x
      simp only [top, Pi.mul_apply, Pi.neg_apply, Function.comp_apply, Pi.sub_apply, r, hh]
      change 1 - a.val x * F (q x) = -a.val x * (F (q x) - (a.val x)⁻¹)
      field_simp
      ring
    have hmul : meromorphicOrderAt ((-a.val) * ((F-r) ∘ q)) z =
        meromorphicOrderAt ((F-r) ∘ q) z :=
      meromorphicOrderAt_mul_of_ne_zero (ha z).neg (by simpa using haz)
    have hm : (12 : WithTop ℤ) ≤ meromorphicOrderAt top z := by
      rw [meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds), hmul, ((hFa.sub hra).comp hq).meromorphicOrderAt_eq]
      generalize h : analyticOrderAt ((F-r) ∘ q) z = o at hcJ ⊢
      cases o with
      | top => simp
      | coe k =>
        change (↑(12 : ℤ) : WithTop ℤ) ≤ ↑((k : ℕ) : ℤ)
        exact WithTop.coe_le_coe.mpr (by exact_mod_cast hcJ)
    change 0 ≤ meromorphicOrderAt (top / thetaOne τ ^ 12) z
    rw [meromorphicOrderAt_div (htop.analyticAt z).meromorphicAt ((thetaOne_analytic τ z).pow 12).meromorphicAt,
      meromorphicOrderAt_pow (thetaOne_analytic τ z).meromorphicAt, thetaOne_order_of_zero τ z hz, mul_one]
    rw [sub_eq_add_neg]
    have hzero : (12 : WithTop ℤ) + -(12 : WithTop ℤ) = 0 := rfl
    have hh := add_le_add_right hm (-(12 : WithTop ℤ))
    rw [add_comm (-(12 : WithTop ℤ)) (12 : WithTop ℤ), hzero,
      add_comm (-(12 : WithTop ℤ)) (meromorphicOrderAt top z)] at hh
    exact hh
  let C := extend τ 0 R
  have hc : Differentiable ℂ C := fun z ↦
    (extend_analytic τ 0 hR han (by simpa using hord) z).differentiableAt
  have he (z : ℂ) (hz : thetaOne τ z ≠ 0) : a.val z * b.val z + thetaOne τ z ^ 12 * C z = 1 := by
    rw [show C z = R z by simpa [C] using extend_eq_of_analytic τ 0 hR (han z hz)]
    change a.val z * b.val z + thetaOne τ z ^ 12 * ((1-a.val z*b.val z) / thetaOne τ z ^ 12) = 1
    field_simp
    ring
  have hC : Periodic C 1 := by
    have hf := evaluate_eq_off τ (hc.comp (differentiable_id.add_const 1)) hc (fun z hz ↦ by
      have htheta := (thetaCylinder τ).property.2 z
      simp only [thetaCylinder_eq τ] at htheta
      have hz1 : thetaOne τ (z+1) ≠ 0 := htheta ▸ hz
      have h := he (z+1) hz1
      rw [a.property.2 z, b.property.2 z, htheta] at h
      have hh := he z hz
      exact mul_left_cancel₀ (pow_ne_zero 12 hz) (add_left_cancel (h.trans hh.symm)))
    exact fun z ↦ congrFun hf z
  refine ⟨b, ⟨C, hc, hC⟩, ?_⟩
  apply Subtype.ext
  change (a.val * b.val + (thetaCylinder τ).val ^ 12 * C) = 1
  rw [thetaCylinder_eq]
  have hθd : Differentiable ℂ (thetaOne τ) := fun z ↦ (thetaOne_analytic τ z).differentiableAt
  exact evaluate_eq_off τ ((a.property.1.mul b.property.1).add ((hθd.pow 12).mul hc))
    (differentiable_const 1) he

theorem exists_transverseField (τ : UpperHalfPlane) : Nonempty (TransverseField τ) := by
  obtain ⟨b, c, h⟩ := exists_cubic_cylinder_bezout τ
  exact ⟨transverseField_of_interpolation τ b c h⟩

end FormalNeighborhoods.CubicPresentation