module

public import FormalNeighborhoods.Naturality.Metric

/-! Transport of the differential equation on the harmonic side. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}


open TauCeti
namespace Marking

variable (A : Marking d d')

theorem point_deriv (z : ℂ) : HasDerivAt A.point A.α z := by
  have e := ((hasDerivAt_id' z).const_mul A.α).add_const A.t
  rw [mul_one] at e
  exact e

theorem point_wirtinger {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (A.point z)) :
    wirtingerDeriv (f ∘ A.point) z 1 = A.α * wirtingerDeriv f (A.point z) 1 := by
  have he := wirtingerDeriv_add_conjWirtingerDeriv (f ∘ A.point) z 1
  rw [conjWirtingerDeriv_comp_eq_conj_smul hf (A.point_deriv z),
    fderiv_comp z hf ((A.point_deriv z).differentiableAt.restrictScalars ℝ),
    (A.point_deriv z).hasFDerivAt.restrictScalars ℝ |>.fderiv, ContinuousLinearMap.comp_apply,
    show ((ContinuousLinearMap.toSpanSingleton ℂ A.α).restrictScalars ℝ) 1 =
      A.α by exact one_smul ℂ A.α, fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv] at he
  exact add_right_cancel he

theorem period_ratio :
    A.α * (d.τ - conj d.τ) * conj A.α = d'.τ - conj d'.τ := by
  have hi (w : ℂ) : w - conj w = 2 * Complex.I * (w.im : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [hi,hi,← A.area_complex]
  ring

theorem D_transport {F : Series} (eF : SmoothCoeffs F) :
    C (fun _ ↦ A.α) * D d (A.transport F) = A.transport (D d' F) := by
  ext i z
  have hr := (A.regular z).pow i
  have hf := (eF i).differentiable (by simp) (A.point z)
  have eg : coeff i (A.transport F) = fun w ↦ (A.r ^ i) w * (coeff i F ∘ A.point) w :=
    funext (A.coeff_transport _ _)
  rw [coeff_C_mul,Pi.mul_apply,coeff_transport,D,D,coeff_mk,coeff_mk,eg,
    normalD_mul _ (hr.restrictScalars ℝ) (hf.comp z ((A.point_deriv z).differentiableAt.restrictScalars ℝ)),
    (normalD_eq_zero_iff d.hτ (hr.restrictScalars ℝ)).mpr hr,mul_zero,add_zero,
    normalD,normalD,conjWirtingerDeriv_comp_eq_conj_smul hf (A.point_deriv z),← A.period_ratio]
  rw [Pi.pow_apply]
  change A.α * (A.r z ^ i * (-(d.τ - conj d.τ) *
    (conj A.α * conjWirtingerDeriv (coeff i F) (A.point z) 1))) = _
  ring

theorem nabla_transport {F : Series} (eF : SmoothCoeffs F) :
    nabla d (A.transport F) = C (fun _ ↦ A.α) * A.transport (nabla d' F) := by
  ext i z
  let f := coeff i F
  have hr := (A.multiplier_deriv z).pow i
  have hf := (eF i).differentiable (by simp) (A.point z)
  have eg : coeff i (A.transport F) = fun w ↦ (A.r ^ i) w * (f ∘ A.point) w :=
    funext (A.coeff_transport _ _)
  have he := wirtingerDeriv_smul_apply (hr.differentiableAt.restrictScalars ℝ)
    (hf.comp z ((A.point_deriv z).differentiableAt.restrictScalars ℝ)) (1 : ℂ)
  simp only [smul_eq_mul, A.point_wirtinger hf,hr.differentiableAt.wirtingerDeriv_eq_fderiv,
    hr.hasFDerivAt.fderiv,ContinuousLinearMap.toSpanSingleton_apply] at he
  rw [coeff_C_mul,Pi.mul_apply,coeff_transport,nabla,nabla,coeff_mk,coeff_mk,eg]
  unfold f
  rw [he]
  simp only [Function.comp_apply,Pi.pow_apply]
  cases i with
  | zero => simp
  | succ i =>
    simp only [Nat.succ_sub_one,pow_succ,Nat.cast_succ]
    ring

/-- Transport a kernel potential by the marking and multiply by the inverse square of its base
scale. -/
def potential (W : Series) := C (fun _ ↦ (A.α^2)⁻¹) * A.transport W

theorem kernel_transport {F W : Series} (eF : SmoothCoeffs F) (e : kernelOp d' W F = 0) :
    kernelOp d (A.potential W) (A.transport F) = 0 := by
  have hu : C (fun _ : ℂ ↦ A.α) * C (fun _ ↦ (A.α^2)⁻¹) * C (fun _ ↦ A.α) = (1 : Series) := by
    rw [← map_mul,← map_mul,← map_one C]
    congr 1
    funext z
    simp only [Pi.mul_apply,Pi.one_apply]
    field_simp [A.scale]
  have hi : IsUnit (C (fun _ : ℂ ↦ A.α) : Series) :=
    (Pi.isUnit_iff.mpr (fun z ↦ isUnit_iff_ne_zero.mpr A.scale : ∀ _ : ℂ, IsUnit A.α)).map C
  apply hi.mul_right_inj.mp
  rw [mul_zero,kernelOp,mul_add,A.D_transport eF,A.nabla_transport eF,
    potential,euler_mul,show euler (C (fun _ : ℂ ↦ (A.α^2)⁻¹)) = 0 by simp [euler],
    zero_mul,zero_add,← show A.transport (euler W) = euler (A.transport W) from linearPull_euler _ _ _]
  calc
    _ = A.transport (D d' F) + (C (fun _ ↦ A.α) * C (fun _ ↦ (A.α^2)⁻¹) * C (fun _ ↦ A.α)) *
        A.transport (euler W) * A.transport (nabla d' F) := by ring
    _ = 0 := by rw [hu,one_mul,← map_mul,← map_add,← kernelOp,e,map_zero]

end Marking
end FormalNeighborhoods
