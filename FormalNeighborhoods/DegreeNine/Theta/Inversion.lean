module

import FormalNeighborhoods.Analysis.QParam
public import FormalNeighborhoods.DegreeNine.Theta.Kernel

/-!
# Inversion of the Gaussian-normalized theta basis
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open scoped Topology

local notation "e" => Function.Periodic.qParam 1

/-- Sum a summable sequence on the integers one residue class at a time. -/
theorem tsum_int_residues {a : ℕ} (ha : 0 < a) {f : ℤ → ℂ} (hf : Summable f) :
    (∑' l, f l) = ∑ r : Fin a, ∑' n : ℤ, f ((r.val : ℤ) + (a : ℤ) * n) := by
  let _ : NeZero a := ⟨ha.ne'⟩
  let r := (Equiv.prodComm (Fin a) ℤ).trans (Int.divModEquiv a).symm
  have hs : Summable (fun p : Fin a × ℤ ↦ f (r p)) := hf.comp_injective r.injective
  rw [← r.tsum_eq f, hs.tsum_prod, tsum_fintype]
  simp [r, Int.divModEquiv_symm_apply, add_comm, mul_comm]

private theorem theta_apply_jacobi (τ : ℂ) (hτ : 0 < τ.im) {a : ℕ} (i : Fin a) (z : ℂ) :
    (theta τ hτ i).val z =
      e (τ * (i.val : ℂ)^2 / (2 * a) + i.val * z) * jacobiTheta₂ (a*z + i.val*τ) (a*τ) := by
  rw [Function.Periodic.qParam_one_add]
  simp only [theta, gaussian, SetLike.val_smul, TauCeti.thetaSectionsBasis_apply,
    TauCeti.characteristicTheta_apply, Complex.ofReal_zero, add_zero, sub_zero, Int.cast_natCast,
    Pi.smul_apply, smul_eq_mul, Function.Periodic.qParam, Complex.ofReal_one, div_one, mul_assoc]

theorem theta_summand (τ : ℂ) (hτ : 0 < τ.im) {a : ℕ} (j : Fin a) (z : ℂ) :
    HasSum (fun n : ℤ ↦
      e (τ * ((j.val : ℂ) + a * n)^2 / (2 * a) + ((j.val : ℂ) + a*n) * z))
      ((theta τ hτ j).val z) := by
  rw [theta_apply_jacobi]
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
  have haR : (0 : ℝ) < a := by exact_mod_cast j.pos
  have hi : 0 < ((a : ℂ) * τ).im := by
    simpa [Complex.mul_im] using mul_pos haR hτ
  refine ((hasSum_jacobiTheta₂_term _ hi).mul_left
    (e (τ * (j.val : ℂ)^2 / (2 * a) + j.val * z))).congr_fun fun n ↦ ?_
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, jacobiTheta₂_term,
    ← Complex.exp_add]
  congr 1
  field_simp
  ring

private theorem jacobi_residue_sum (τ : ℂ) (hτ : 0 < τ.im) {a : ℕ} (i : Fin a) (z : ℂ) :
    jacobiTheta₂ (z - i.val / (a : ℂ)) (τ / (a : ℂ)) =
      ∑ j : Fin a, e (-(i.val : ℂ) * j.val / a) * (theta τ hτ j).val z := by
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have haR : (0 : ℝ) < a := by exact_mod_cast i.pos
  have hu : 0 < (τ / (a : ℂ)).im := by
    rw [show (a : ℂ) = ((a : ℝ) : ℂ) by simp, Complex.div_ofReal_im]
    exact div_pos hτ haR
  let f := fun n : ℤ ↦ jacobiTheta₂_term n (z - i.val / (a : ℂ)) (τ / (a : ℂ))
  have hs : Summable f := (hasSum_jacobiTheta₂_term _ hu).summable
  change (∑' (n : ℤ), f n) = _
  rw [tsum_int_residues i.pos hs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  symm
  refine ((theta_summand τ hτ j z).mul_left (e (-(i.val : ℂ) * j.val / a))).unique ?_
  have hinj : Function.Injective (fun n : ℤ ↦ (j.val : ℤ) + (a : ℤ)*n) := by
    intro p q hpq
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr i.pos.ne') (add_left_cancel hpq)
  apply (hs.comp_injective hinj).hasSum.congr_fun
  intro n
  let q : ℂ := (j.val : ℂ) + a*n
  have hr : (((j.val : ℤ) + (a : ℤ)*n : ℤ) : ℂ) = q := by simp [q]
  have hn : e ((-(i.val : ℤ) * n : ℤ) : ℂ) = 1 := Function.Periodic.qParam_one_intCast _
  have hf : f ((j.val : ℤ) + (a : ℤ)*n) =
      e (τ * q^2 / (2*a) + q*z - i.val*q/a) := by
    simp only [f, Function.Periodic.qParam, Complex.ofReal_one, div_one, jacobiTheta₂_term, hr]
    congr 1
    field_simp
    ring
  change e _ * e (τ * q^2 / (2*a) + q*z) = f ((j.val : ℤ) + (a : ℤ)*n)
  rw [hf]
  have harg : τ * q^2 / (2*a) + q*z - i.val*q/a =
      -(i.val : ℂ)*j.val/a + (τ * q^2 / (2*a) + q*z) +
        ((-(i.val : ℤ) * n : ℤ) : ℂ) := by
    push_cast
    dsimp only [q]
    field_simp
    ring
  rw [harg, Function.Periodic.qParam_one_add _ (((-(i.val : ℤ) * n : ℤ) : ℂ)), hn, mul_one,
    Function.Periodic.qParam_one_add (-(i.val : ℂ) * j.val / a)]

private theorem sqrt_div_nat (z : ℂ) (hz : z ≠ 0) {a : ℕ} (ha : 0 < a) :
    Complex.sqrt (z / (a : ℂ)) = Complex.sqrt z / (Real.sqrt a : ℂ) := by
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  rw [sqrt_eq_exp (div_ne_zero hz haC), sqrt_eq_exp hz]
  have hrewrite : z / (a : ℂ) = ((a : ℝ)⁻¹ : ℂ) * z := by simp [div_eq_mul_inv, mul_comm]
  rw [hrewrite, ← Complex.ofReal_inv, Complex.log_ofReal_mul (inv_pos.mpr haR) hz,
    add_div, Complex.exp_add, Real.log_inv, Complex.ofReal_neg, neg_div, Complex.exp_neg]
  have he : Complex.exp ((Real.log a : ℂ) / 2) = Real.sqrt a := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos haR]
    push_cast
    congr 1
    ring
  rw [he]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- Inversion in the Gaussian-normalized theta basis. -/
theorem theta_invert (τ : ℂ) (hτ : 0 < τ.im) (hτ' : 0 < (-1/τ).im) {a : ℕ}
    (i : Fin a) (z : ℂ) :
    (theta (-1/τ) hτ' i).val (z/τ) =
      J τ / (Real.sqrt a : ℂ) * e ((a : ℂ)*z^2/(2*τ)) *
        ∑ j : Fin a, e (-(i.val : ℂ) * j.val / a) * (theta τ hτ j).val z := by
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have ht : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hBase : (-Complex.I * τ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ht
  have hRoot : Complex.sqrt (-Complex.I * (τ / (a : ℂ))) ≠ 0 := by
    rw [← mul_div_assoc, sqrt_eq_exp (div_ne_zero hBase ha)]
    exact Complex.exp_ne_zero _
  have hAlg₁ : (a : ℂ) * (z / τ) + i.val * (-1 / τ) = (z - i.val / a) / (τ/a) := by
    field_simp
    ring
  have hAlg₂ : (a : ℂ) * (-1 / τ) = -1 / (τ/a) := by
    field_simp
  have hJac := jacobiTheta₂_functional_equation (z - i.val / (a : ℂ)) (τ / a)
  rw [show (1 / 2 : ℂ) = 2⁻¹ by simp, ← Complex.sqrt] at hJac
  let r := Complex.sqrt (-Complex.I * (τ / (a : ℂ)))
  let A := (Real.pi : ℂ) * Complex.I * (z - i.val / (a : ℂ))^2 / (τ/a)
  have hcanc : r * Complex.exp A * (1 / r * Complex.exp (-A)) = 1 := by
    rw [one_div]
    calc
      r * Complex.exp A * (r⁻¹ * Complex.exp (-A)) =
          (r * r⁻¹) * (Complex.exp A * Complex.exp (-A)) := by ac_rfl
      _ = 1 := by rw [mul_inv_cancel₀ hRoot, ← Complex.exp_add, add_neg_cancel,
          Complex.exp_zero, one_mul]
  have hInv :
      jacobiTheta₂ ((z - i.val / (a : ℂ)) / (τ/a)) (-1 / (τ/a)) =
        Complex.sqrt (-Complex.I * (τ / a)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (z - i.val / a)^2 / (τ/a)) *
          jacobiTheta₂ (z - i.val / a) (τ/a) := by
    rw [hJac, ← mul_assoc]
    change _ = (r * Complex.exp A * (1 / r * Complex.exp (-(Real.pi : ℂ) *
      Complex.I * (z - i.val / a)^2 / (τ/a)))) * _
    rw [show -(Real.pi : ℂ) * Complex.I * (z - i.val / a)^2 / (τ/a) = -A by
      simp [A, neg_mul, neg_div], hcanc, one_mul]
  have hscale : Complex.sqrt (-Complex.I * (τ / (a : ℂ))) = J τ / (Real.sqrt a : ℂ) := by
    simpa only [J, mul_div_assoc] using sqrt_div_nat _ hBase i.pos
  have hexp : e ((-1 / τ) * (i.val : ℂ)^2 / (2*a) + i.val*(z/τ)) * Complex.exp A =
      e ((a : ℂ)*z^2/(2*τ)) := by
    simp only [A, Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  rw [theta_apply_jacobi, hAlg₁, hAlg₂, hInv, hscale, jacobi_residue_sum τ hτ i z, ← hexp]
  change e _ * (J τ / _ * Complex.exp A * _) = _
  ac_rfl

end DegreeNine
