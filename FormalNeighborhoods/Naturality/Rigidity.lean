module

public import FormalNeighborhoods.Naturality.Discrepancy

/-! Rigidity of the marked harmonic equation by elimination of the first
nonzero discrepancy. The base discrepancy is divided by the tangent
multiplier and the transverse discrepancy by the normal multiplier. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}

open CategoryTheory TauCeti
variable {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}
    {P : Cylinder d Y} {Q : Cylinder d' Y'}
    {s : HarmonicChart h μ} {t : HarmonicChart h' ν}
    {L : formalPlane ⟶ formalPlane} {A : Marking d d'}


namespace MarkedSolution

variable (u v : MarkedSolution t A)

private theorem base_step (hm : 0 < m) (ha : JetEq m (thetaPotential u.c) (thetaPotential v.c))
    (hz : JetEq m u.Z v.Z) (hv : JetEq (m+1) u.V v.V) :
    coeff m u.Z = coeff m v.Z ∧ coeff m (thetaPotential u.c) = coeff m (thetaPotential v.c) := by
  let p := coeff m u.Z - coeff m v.Z
  let q := coeff m (thetaPotential (u.c - v.c))
  have hs : ContDiff ℝ ∞ p := (u.ez _).sub (v.ez _)
  have hc : ContDiff ℝ ∞ (fun z ↦ A.α⁻¹ * p z) := contDiff_const.mul hs
  have hp : CoefficientLaw d m (fun z ↦ A.α⁻¹ * p z) := by
    intro l z
    rw [mul_left_comm]
    exact congrArg (A.α⁻¹ * ·) (u.discrepancy_base v hm hz hv l z)
  have hq : CoefficientLaw d m q := by
    intro l z
    have e := congrFun (congrArg (coeff m) (deckPull_thetaPotential (u.c - v.c) l)) z
    simpa only [deckPull,coeff_mk] using e
  have hn (z : ℂ) : normalNabla d m q z = 0 := by
    unfold q
    rw [← coeff_nabla,nabla_thetaPotential,map_zero,Pi.zero_apply]
  have hD (z : ℂ) : normalD d.τ (fun w ↦ A.α⁻¹ * p w) z = -(m : ℂ) * q z := by
    have ec : DifferentiableAt ℂ (fun _ : ℂ ↦ A.α⁻¹) z := differentiableAt_const _
    rw [normalD_mul _ (ec.restrictScalars ℝ) (hs.differentiable (by simp) z),
      (normalD_eq_zero_iff d.hτ (ec.restrictScalars ℝ)).mpr ec,mul_zero,add_zero]
    have h₀ : coeff 0 (nabla d u.Z) z = A.α := by
      rw [nabla,coeff_mk,u.z₀,(A.point_deriv z).differentiableAt.wirtingerDeriv_eq_fderiv,
        (A.point_deriv z).hasFDerivAt.fderiv,ContinuousLinearMap.toSpanSingleton_apply]
      simp
    unfold p q
    rw [kernel_difference_at u.ez v.ez u.kz v.kz ha hz,h₀,thetaPotential_sub,map_sub]
    field_simp [A.scale]
  have he := harmonic_exact_zero hm (hc.of_le (by simp))
    ((smooth_thetaPotential (u.c-v.c) m).of_le (by simp)) hp hq hD hn
  refine ⟨sub_eq_zero.mp ?_,?_⟩
  · funext z
    exact (mul_eq_zero.mp (congrFun he.1 z)).resolve_left (inv_ne_zero A.scale)
  · have h' := he.2
    rwa [thetaPotential_sub,map_sub,sub_eq_zero] at h'

private theorem normal_step (hm : 0 < m) (ha : JetEq (m+1) (thetaPotential u.c) (thetaPotential v.c))
    (hz : JetEq (m+1) u.Z v.Z) (hv : JetEq (m+1) u.V v.V) :
    coeff (m+1) u.V = coeff (m+1) v.V := by
  let f := coeff (m+1) u.V - coeff (m+1) v.V
  have hf : Differentiable ℂ f := by
    intro z
    have hs := ((u.ev (m+1)).sub (v.ev (m+1))).differentiable (by simp) z
    apply (normalD_eq_zero_iff d.hτ hs).mp
    have he := kernel_difference_at u.ev v.ev u.kv v.kv ha hv z
    rw [show coeff 0 (nabla d u.V) z = 0 by rw [nabla,coeff_mk,u.v₀]; simp,mul_zero] at he
    exact he
  have hd : Differentiable ℂ (fun z ↦ f z / A.r z) := hf.div A.regular A.unit
  have he := normalD_global_zero hm (hd.restrictScalars ℝ) (u.discrepancy_normal v hz hv)
    (funext fun z ↦ (normalD_eq_zero_iff d.hτ ((hd z).restrictScalars ℝ)).mpr (hd z))
  apply sub_eq_zero.mp
  funext z
  exact (div_eq_zero_iff.mp (congrFun he z)).resolve_right (A.unit z)

theorem agree (m : ℕ) :
    JetEq (m+1) (thetaPotential u.c) (thetaPotential v.c) ∧
      JetEq (m+1) u.Z v.Z ∧ JetEq (m+2) u.V v.V := by
  induction m with
  | zero =>
    refine ⟨(eqBelow_one_iff _ _).mpr ?_, (eqBelow_one_iff _ _).mpr ?_, fun j hj ↦ ?_⟩
    · rw [coeff_zero_thetaPotential, coeff_zero_thetaPotential]
    · rw [u.z₀,v.z₀]
    · interval_cases j
      · rw [u.v₀,v.v₀]
      · rw [u.v₁,v.v₁]
  | succ k ih =>
    obtain ⟨ha,hz,hv⟩ := ih
    obtain ⟨ez,ea⟩ := u.base_step v (Nat.succ_pos k) ha hz hv
    have step {F G : Series} {j : ℕ} (e : JetEq j F G) (hj : coeff j F = coeff j G) :
        JetEq (j+1) F G := by
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | ilt
      · exact hj
      · exact e i ilt
    exact ⟨step ha ea,step hz ez,step hv (u.normal_step v (Nat.succ_pos k) (step ha ea) (step hz ez) hv)⟩

end MarkedSolution
end FormalNeighborhoods
