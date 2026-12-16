module

import FormalNeighborhoods.Analysis.QParam
public import FormalNeighborhoods.DegreeNine.Modular.Marking
import TauCeti.Analysis.Complex.Sqrt

/-! # The real and inverted modular laws for the full wall completion -/
@[expose] public section
noncomputable section

namespace DegreeNine

open FormalNeighborhoods
open scoped ComplexConjugate BigOperators
local notation "e" => Function.Periodic.qParam 1

/-- The diagonal of the general, unreduced degree-nine completion. -/
def fullDiagonal (τ : ℂ) (hτ : 0 < τ.im) : Walls :=
  completion (d := data τ hτ) (walls τ) (conj τ)

theorem sigma_nine_eq_theta (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) (i : Fin (9*m)) :
    sigma (data τ hτ) m i = theta τ hτ i := by
  simp [sigma, theta, gaussian, Function.Periodic.qParam, kappa, mul_assoc, mul_div_assoc]

private theorem ext_sigma {d : Data} {m : ℕ} (hm : 0 < m) (A B : Module.Dual ℂ (ThetaPiece d m))
    (h : ∀ i, A (sigma d m i) = B (sigma d m i)) : A = B := by
  apply LinearMap.ext
  intro f
  obtain ⟨x, rfl⟩ := (normalizedBasis d m hm).surjective f
  rw [normalizedBasis_apply, map_sum, map_sum]
  simp only [map_smul, h]

private theorem translate_basis (τ : ℂ) (hτ : 0 < τ.im) (R : ThetaPullback (translateMarking τ hτ))
    (m : ℕ) (i : Fin (9*m)) :
    R.T m (sigma (data (τ+1) (translate_im_pos hτ)) m i) =
      e (phase (9*m) i.val : ℂ) • sigma (data τ hτ) m i := by
  apply Subtype.ext
  funext z
  rw [R.eval]
  simp only [translateMarking, Pi.one_apply, inv_one, one_pow, one_mul, sigma_nine_eq_theta,
    SetLike.val_smul, Pi.smul_apply, smul_eq_mul, neg_div]
  simpa only [sub_eq_add_neg] using theta_translate τ hτ i z

theorem compatible_translate_iff (τ : ℂ) (hτ : 0 < τ.im) (R : ThetaPullback (translateMarking τ hτ))
    (m : ℕ) (hm : 0 < m) (c c' : Walls) :
    CompatibleAt R c c' m ↔ ∀ i, c' m i = e (phase (9*m) i.val : ℂ) * c m i := by
  have he (i : Fin (9*m)) :
      ((translateMarking τ hτ).α ^ 2 • (wallValue c m).comp (R.T m).toLinearMap)
          (sigma (data (τ+1) (translate_im_pos hτ)) m i) = e (phase (9*m) i.val : ℂ) * c m i := by
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, translate_basis,
      map_smul, wallValue_sigma]
    change 1 ^ 2 • _ = _
    simp [smul_eq_mul]
  constructor
  · intro h i
    exact (wallValue_sigma (d := data (τ+1) (translate_im_pos hτ)) c' i).symm.trans
      ((LinearMap.congr_fun h _).trans (he i))
  · intro h
    apply ext_sigma hm _ _
    intro i
    rw [wallValue_sigma, h, he]

private theorem seed_full_translate (i : Fin (9*1)) :
    seed i = e (phase (9*1) i.val : ℂ) * seed i := by
  by_cases hi : 3 ∣ i.val
  · simp only [seed, ite_eq_left hi, mul_one]
    have hi' : i.val = 0 ∨ i.val = 3 ∨ i.val = 6 := by have := i.isLt; omega
    rcases hi' with h|h|h
    · norm_num [h, phase, Function.Periodic.qParam]
    · have hq : (phase (9*1) i.val : ℂ) = ((-1 : ℤ) : ℂ) := by norm_num [h, phase]
      rw [hq, Function.Periodic.qParam_one_intCast]
    · have hq : (phase (9*1) i.val : ℂ) = ((-1 : ℤ) : ℂ) := by norm_num [h, phase]
      rw [hq, Function.Periodic.qParam_one_intCast]
  · simp [seed, hi]

/-- The full diagonal completion transforms by the full translation matrix. -/
theorem full_diagonal_translate (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) (hm : 0 < m) (i : Fin (9*m)) :
    fullDiagonal (τ+1) (translate_im_pos hτ) m i =
      e (phase (9*m) i.val : ℂ) * fullDiagonal τ hτ m i := by
  obtain ⟨hR⟩ := existsUnique_thetaPullback (translateMarking τ hτ)
  let R := hR.default
  have hc : CompatibleAt R (walls τ) (walls (τ+1)) 1 :=
    (compatible_translate_iff τ hτ R 1 Nat.one_pos _ _).2 (by
      rw [(reconstruction τ hτ).1.1, (reconstruction (τ+1) (translate_im_pos hτ)).1.1]
      exact seed_full_translate)
  exact (compatible_translate_iff τ hτ R m hm _ _).1
    (completion_compatible_of_first hτ (translate_im_pos hτ) _ R hc m hm) i

private theorem invert_symbol (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) (hm : 0 < m) :
    τ⁻¹ ^ 2 * (-(J τ)^3)^m * J τ = (-1 : ℂ)^(m+1) * J τ^(3*(m-1)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ hτ.ne' (by simp [h])
  have hj : J τ ^ 2 = -Complex.I * τ := Complex.sq_sqrt _
  have hx : τ⁻¹ ^ 2 * J τ ^ 4 = -1 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, hj, mul_pow, neg_sq, Complex.I_sq,
      neg_one_mul, mul_neg, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hτ0)]
  have hM : 3*m+1 = 4+3*(m-1) := by omega
  calc
    _ = (-1 : ℂ)^m * (τ⁻¹ ^ 2 * J τ^(3*m+1)) := by
      rw [show -(J τ)^3 = (-1 : ℂ)*J τ^3 by ring, mul_pow, ← pow_mul, pow_succ]
      ring
    _ = _ := by rw [hM, pow_add, ← mul_assoc (τ⁻¹ ^ 2), hx, pow_succ (-1 : ℂ) m, mul_assoc]

private theorem invert_basis (τ : ℂ) (hτ : 0 < τ.im) (R : ThetaPullback (invertMarking τ hτ))
    (m : ℕ) (i : Fin (9*m)) :
    R.T m (sigma (data (-1/τ) (TauCeti.im_neg_one_div_pos hτ)) m i) =
      ((-(J τ)^3)^m * J τ / (Real.sqrt (9*m : ℕ) : ℂ)) •
        ∑ j : Fin (9*m), e (-(i.val : ℂ)*j.val/(9*m)) • sigma (data τ hτ) m j := by
  apply Subtype.ext
  funext z
  rw [R.eval, sigma_nine_eq_theta, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
    sigma_nine_eq_theta, invertMarking, add_zero]
  have h := theta_invert τ hτ (TauCeti.im_neg_one_div_pos hτ) i z
  simp only [div_eq_mul_inv z τ, mul_comm z τ⁻¹] at h
  rw [h]
  have hphase : e (((9*m : ℕ) : ℂ)*z^2/(2*τ)) =
      Complex.exp (κ*9*z^2/(2*τ))^m := by
    rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    norm_num [κ]
    ring
  rw [hphase, mul_inv, inv_inv, mul_pow, mul_assoc, ← mul_assoc
    ((Complex.exp (κ * 9 * z ^ 2 / (2 * τ)))⁻¹ ^ m), mul_comm
      ((Complex.exp (κ * 9 * z ^ 2 / (2 * τ)))⁻¹ ^ m)]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hz : Complex.exp (κ * 9 * z ^ 2 / (2 * τ)) ^ m ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  rw [inv_pow]
  field_simp

theorem compatible_invert_iff (τ : ℂ) (hτ : 0 < τ.im) (R : ThetaPullback (invertMarking τ hτ))
    (m : ℕ) (hm : 0 < m) (c c' : Walls) :
    CompatibleAt R c c' m ↔ ∀ i, c' m i =
      (-1 : ℂ)^(m+1) * J τ^(3*(m-1)) / (Real.sqrt (9*m : ℕ) : ℂ) *
        ∑ j : Fin (9*m), e (-(i.val : ℂ)*j.val/(9*m)) * c m j := by
  have he (i : Fin (9*m)) :
      ((invertMarking τ hτ).α ^ 2 • (wallValue c m).comp (R.T m).toLinearMap)
          (sigma (data (-1/τ) (TauCeti.im_neg_one_div_pos hτ)) m i) =
        (-1 : ℂ)^(m+1) * J τ^(3*(m-1)) / (Real.sqrt (9*m : ℕ) : ℂ) *
          ∑ j : Fin (9*m), e (-(i.val : ℂ)*j.val/(9*m)) * c m j := by
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, invert_basis,
      map_smul, map_sum, wallValue_sigma, smul_eq_mul]
    change τ⁻¹ ^ 2 * (_ * _) = _
    rw [← mul_assoc, ← mul_div_assoc, ← mul_assoc, invert_symbol τ hτ m hm]
  constructor
  · intro h i
    exact (wallValue_sigma (d := data (-1/τ) (TauCeti.im_neg_one_div_pos hτ)) c' i).symm.trans
      ((LinearMap.congr_fun h _).trans (he i))
  · intro h
    apply ext_sigma hm _ _
    intro i
    rw [wallValue_sigma, h, he]


/-- The `i`th power of the negative-phase primitive cubic root of unity. -/
def thirdRoot (i : ℕ) : ℂ := e (-(i : ℂ)/3)

private theorem thirdRoot_pow (i r : ℕ) : thirdRoot i ^ r = e (-(i : ℂ)*r/3) := by
  rw [thirdRoot, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 1
  ring

private theorem thirdRoot_one_iff (i : ℕ) : thirdRoot i = 1 ↔ 3 ∣ i := by
  constructor
  · intro h
    have he : Complex.exp (-κ * (i : ℂ)/3) = Complex.exp 0 := by
      convert h using 1
      · rw [thirdRoot, Function.Periodic.qParam]
        congr 1
        norm_num [κ, Complex.ofReal_one]
        ring
      · simp
    rw [Complex.exp_eq_exp_iff_exists_int] at he
    obtain ⟨n, hn⟩ := he
    have hk : κ ≠ 0 := by
      unfold κ
      exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hh : (i : ℂ) = ((3 * (-n) : ℤ) : ℂ) := by
      apply mul_left_cancel₀ hk
      change -κ * (i : ℂ)/3 = 0+(n : ℂ)*κ at hn
      push_cast
      linear_combination -3*hn
    have hI : (3 : ℤ) ∣ (i : ℤ) := ⟨-n, by exact_mod_cast hh⟩
    exact_mod_cast hI
  · rintro ⟨n,rfl⟩
    have h : -(↑(3*n) : ℂ)/3 = (-(n : ℤ) : ℤ) := by push_cast; ring
    rw [thirdRoot, h, Function.Periodic.qParam_one_intCast]

theorem thirdRoot_sum (i : ℕ) :
    1 + thirdRoot i + thirdRoot i ^ 2 = if 3 ∣ i then 3 else 0 := by
  have hc : thirdRoot i^3 = 1 := by
    rw [thirdRoot_pow]
    norm_num only [Nat.cast_ofNat]
    rw [show -(i : ℂ)*3/3 = (-(i : ℤ) : ℤ) by push_cast; ring, Function.Periodic.qParam_one_intCast]
  by_cases hi : 3 ∣ i
  · rw [ite_eq_left hi, (thirdRoot_one_iff i).2 hi]
    norm_num
  · rw [ite_eq_right hi]
    apply mul_left_cancel₀ (sub_ne_zero.mpr ((thirdRoot_one_iff i).not.mpr hi))
    linear_combination hc

private theorem seed_full_fourier (i : Fin (9*1)) :
    seed i = ((Real.sqrt (9 : ℕ) : ℂ))⁻¹ *
      ∑ j : Fin (9*1), e (-(i.val : ℂ)*j.val/(9*1)) * seed j := by
  have hsum : (∑ j : Fin (9*1), e (-(i.val : ℂ)*j.val/(9*1)) * seed j) =
      1 + thirdRoot i.val + thirdRoot i.val^2 := by
    rw [thirdRoot_pow]
    simp [Fin.sum_univ_succ, seed, thirdRoot]
    ring_nf
    simp [Function.Periodic.qParam]
  have hr : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsum, thirdRoot_sum]
  change seed i = ((Real.sqrt (9 : ℝ) : ℂ))⁻¹ * _
  rw [hr]
  by_cases h : 3 ∣ i.val <;> simp [seed, h]

/-- The full diagonal completion transforms by the full finite Fourier matrix and its inversion
factor. -/
theorem full_diagonal_invert (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) (hm : 0 < m) (i : Fin (9*m)) :
    fullDiagonal (-1/τ) (TauCeti.im_neg_one_div_pos hτ) m i =
      (-1 : ℂ)^(m+1) * J τ^(3*(m-1)) / (Real.sqrt (9*m : ℕ) : ℂ) *
        ∑ j : Fin (9*m), e (-(i.val : ℂ)*j.val/(9*m)) * fullDiagonal τ hτ m j := by
  obtain ⟨hR⟩ := existsUnique_thetaPullback (invertMarking τ hτ)
  let R := hR.default
  have hc : CompatibleAt R (walls τ) (walls (-1/τ)) 1 :=
    (compatible_invert_iff τ hτ R 1 Nat.one_pos _ _).2 (by
      rw [(reconstruction τ hτ).1.1, (reconstruction (-1/τ) (TauCeti.im_neg_one_div_pos hτ)).1.1]
      intro i
      norm_num only [Nat.sub_self, Nat.mul_zero, pow_zero, Nat.reduceAdd, neg_sq, one_pow, mul_one, one_div,
        Nat.cast_one]
      simpa only [Nat.cast_ofNat, mul_one] using seed_full_fourier i)
  exact (compatible_invert_iff τ hτ R m hm _ _).1
    (completion_compatible_of_first hτ (TauCeti.im_neg_one_div_pos hτ) _ R hc m hm) i

end DegreeNine
