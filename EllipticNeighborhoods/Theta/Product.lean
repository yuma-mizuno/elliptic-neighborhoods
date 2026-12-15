module

public import EllipticNeighborhoods.Analysis.Modes
public import EllipticNeighborhoods.Completion.Equation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The Fourier coefficients of products of normalized theta sections. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Interval Topology

/-- Every integer in the residue class has a unique integer parameter. -/
def residueParam (D : ℕ) (j : Fin D) : ℤ ≃ {p : ℤ // p % (D : ℤ) = j.val} := by
  have hD : 0 < (D : ℤ) := by exact_mod_cast j.pos
  have h0 : (D : ℤ) ≠ 0 := hD.ne'
  have hj : (j.val : ℤ) < D := by exact_mod_cast j.isLt
  refine Equiv.ofBijective (fun n ↦ ⟨(j.val : ℤ) + n * D, ?_⟩) ⟨?_, ?_⟩
  · rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) hj]
  · intro a b hab
    have hab' : (j.val : ℤ) + a * D = (j.val : ℤ) + b * D := congrArg Subtype.val hab
    exact mul_right_cancel₀ h0 (add_left_cancel hab')
  · rintro ⟨p, hp⟩
    refine ⟨p / D, Subtype.ext ?_⟩
    change (j.val : ℤ) + p / D * D = p
    have h := Int.emod_add_ediv_mul p (D : ℤ)
    rw [hp] at h
    exact h

theorem residueParam_apply (D : ℕ) (j : Fin D) (n : ℤ) :
    ((residueParam D j n).val : ℤ) = (j.val : ℤ) + n * D := rfl

/-- The theta basis normalized by the `q`-power of its first Fourier term. -/
theorem sigma_hasSum (d : Data) (m : ℕ) (j : Fin (d.n * m)) (z : ℂ) :
    HasSum (thetaTerm d m j z) ((sigma d m j).val z) := by
  let D := d.n * m
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
  let f (p : ℤ) := Complex.exp (kappa * (d.τ * (p : ℂ) ^ 2 / (2 * d.n * m) + p * z))
  have hterm : thetaTerm d m j z = ({p : ℤ | p % (D : ℤ) = j.val} : Set ℤ).indicator f := by
    funext p
    simp only [thetaTerm, Set.indicator, Set.mem_ofPred, D, f]
  rw [hterm, ← hasSum_subtype_iff_indicator]
  apply (residueParam D j).hasSum_iff.mp
  have hval : (sigma d m j).val z =
      Complex.exp (kappa * d.τ * (j.val : ℂ) ^ 2 / (2 * d.n * m)) *
        TauCeti.characteristicTheta D d.τ 0 0 j.val z := by
    unfold sigma
    rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, TauCeti.thetaSectionsBasis_apply]
  rw [hval]
  refine ((TauCeti.hasSum_characteristicTheta j.pos d.hτ 0 0 (j.val : ℤ) z).mul_left
    (Complex.exp (kappa * d.τ * (j.val : ℂ) ^ 2 / (2 * d.n * m)))).congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, f, residueParam_apply, ← Complex.exp_add, kappa]
  congr 1
  push_cast
  have hn : (d.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.hn.ne'
  have hm : (m : ℂ) ≠ 0 := by
    exact fun h ↦ hD (by simp [D, h])
  field_simp [hn, hm]
  simp only [D, Nat.cast_mul]
  ring

theorem thetaTerm_eq_amplitude (d : Data) (m : ℕ) (j : Fin (d.n * m))
    (z : ℂ) (p : ℤ) :
    thetaTerm d m j z p = thetaTerm d m j 0 p * Complex.exp (kappa * p * z) := by
  unfold thetaTerm
  split_ifs
  · rw [← Complex.exp_add]
    congr 1
    ring
  · simp

theorem norm_exp_integer_frequency (p : ℤ) (t : ℝ) :
    ‖Complex.exp (kappa * p * t)‖ = 1 := by
  rw [show kappa * p * t = ((2 * Real.pi * p * t : ℝ) : ℂ) * I by
    unfold kappa
    push_cast
    ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem integral_exp_integer_frequency (p : ℤ) :
    (∫ t in (0 : ℝ)..1, Complex.exp (kappa * (p : ℂ) * (t : ℂ))) =
      if p = 0 then 1 else 0 := by
  split_ifs with hp
  · simp [hp]
  · have hp' : (p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hp
    have hc : kappa * (p : ℂ) ≠ 0 := by
      unfold kappa
      exact mul_ne_zero (mul_ne_zero (by positivity) I_ne_zero) hp'
    rw [integral_exp_mul_complex hc]
    simp only [ofReal_zero, ofReal_one, mul_zero, mul_one, Complex.exp_zero]
    rw [mul_comm kappa, kappa, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

set_option maxHeartbeats 1000000 in
/-- The coefficient of the product is the convolution of the two Fourier series. -/
theorem sigma_product_coefficient (d : Data) (a b : ℕ)
    (i : Fin (d.n * a)) (j : Fin (d.n * b)) (k : ℤ) :
    HasSum (fun p : ℤ ↦ thetaTerm d a i 0 p * thetaTerm d b j 0 (k - p))
      (TauCeti.twistedFourierCoeff 0 (fun z ↦ (sigma d a i).val z * (sigma d b j).val z) k) := by
  let A := thetaTerm d a i 0
  let B := thetaTerm d b j 0
  let F (pq : ℤ × ℤ) : C(ℝ, ℂ) :=
    ⟨fun t ↦ (A pq.1 * B pq.2) * Complex.exp (kappa * ((pq.1 + pq.2 - k : ℤ) : ℂ) * t),
      by fun_prop⟩
  have hnormA : Summable (fun p ↦ ‖A p‖) := summable_norm_iff.mpr (sigma_hasSum d a i 0).summable
  have hnormB : Summable (fun q ↦ ‖B q‖) := summable_norm_iff.mpr (sigma_hasSum d b j 0).summable
  have hbound : Summable (fun pq : ℤ × ℤ ↦ ‖A pq.1‖ * ‖B pq.2‖) :=
    summable_mul_of_summable_norm (f := fun p ↦ ‖A p‖) (g := fun q ↦ ‖B q‖)
      (by simpa using hnormA) (by simpa using hnormB)
  have hnorm (pq : ℤ × ℤ) (t : ℝ) : ‖F pq t‖ = ‖A pq.1‖ * ‖B pq.2‖ := by
    change ‖(A pq.1 * B pq.2) * Complex.exp (kappa * ((pq.1 + pq.2 - k : ℤ) : ℂ) * t)‖ = _
    rw [norm_mul, norm_mul, norm_exp_integer_frequency, mul_one]
  have hsum : Summable (fun pq : ℤ × ℤ ↦
      ‖(F pq).restrict (⟨[[(0 : ℝ), 1]], isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) :=
    hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun pq ↦
      (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun t ↦ by
        simp only [ContinuousMap.restrict_apply, hnorm, le_refl]
  have hpoint (t : ℝ) :
      HasSum (fun pq : ℤ × ℤ ↦ F pq t)
        (Complex.exp (-kappa * (k : ℂ) * (t : ℂ)) *
          ((sigma d a i).val t * (sigma d b j).val t)) := by
    have hprod : Summable (fun pq : ℤ × ℤ ↦ thetaTerm d a i t pq.1 * thetaTerm d b j t pq.2) := by
      apply summable_mul_of_summable_norm
      · simp only [thetaTerm_eq_amplitude d a i (t : ℂ), norm_mul, norm_exp_integer_frequency, mul_one]
        exact hnormA
      · simp only [thetaTerm_eq_amplitude d b j (t : ℂ), norm_mul, norm_exp_integer_frequency, mul_one]
        exact hnormB
    refine (((sigma_hasSum d a i t).mul (sigma_hasSum d b j t) hprod).mul_left
      (Complex.exp (-kappa * (k : ℂ) * (t : ℂ)))).congr_fun fun pq ↦ ?_
    simp only [thetaTerm_eq_amplitude d a i (t : ℂ), thetaTerm_eq_amplitude d b j (t : ℂ)]
    symm
    change Complex.exp (-kappa * (k : ℂ) * (t : ℂ)) *
        ((A pq.1 * Complex.exp (kappa * (pq.1 : ℂ) * (t : ℂ))) *
          (B pq.2 * Complex.exp (kappa * (pq.2 : ℂ) * (t : ℂ)))) =
        (A pq.1 * B pq.2) * Complex.exp (kappa * ((pq.1 + pq.2 - k : ℤ) : ℂ) * t)
    push_cast
    rw [show kappa * ((pq.1 : ℂ) + pq.2 - k) * t =
      -kappa * (k : ℂ) * t + kappa * (pq.1 : ℂ) * t + kappa * (pq.2 : ℂ) * t by ring,
      Complex.exp_add, Complex.exp_add]
    ring
  have hint := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hsum
  have hv : (∫ t in (0 : ℝ)..1, ∑' pq : ℤ × ℤ, F pq t) =
      TauCeti.twistedFourierCoeff 0 (fun z ↦ (sigma d a i).val z * (sigma d b j).val z) k := by
    rw [TauCeti.twistedFourierCoeff_eq_integral]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [(hpoint t).tsum_eq]
    simp [kappa]
  rw [hv] at hint
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    ⟨fun pq ↦ (pq.1, pq.2 - pq.1), fun pq ↦ (pq.1, pq.1 + pq.2),
      by intro pq; simp, by intro pq; simp⟩
  have hfiber := e.hasSum_iff.mpr hint
  refine hfiber.prod_fiberwise fun p ↦ ?_
  refine (hasSum_ite_eq k (A p * B (k - p))).congr_fun fun q ↦ ?_
  change (∫ t in (0 : ℝ)..1, (A p * B (q - p)) *
      Complex.exp (kappa * ((p + (q - p) - k : ℤ) : ℂ) * (t : ℂ))) = _
  rw [intervalIntegral.integral_const_mul, integral_exp_integer_frequency,
    show p + (q - p) - k = q - k by omega]
  simp only [sub_eq_zero]
  split_ifs with h
  · simp [h]
  · simp

private theorem product_exponent (N a b p k : ℂ)
    (hN : N ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    p ^ 2 / (2 * N * a) + (k - p) ^ 2 / (2 * N * b) - k ^ 2 / (2 * N * (a + b)) =
      ((a + b) * p - a * k) ^ 2 / (2 * N * a * b * (a + b)) := by
  field_simp
  ring

/-- Multiply two normalized theta sections, read a Fourier coefficient in the normalized
output basis, then conjugate at the reflected period. -/
theorem productFormula (d : Data) : ProductFormula d := by
  intro u hu a b i j k
  let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
  let K : ℂ := k.val
  let Q := kappa * e.τ * K ^ 2 / (2 * d.n * ((a : ℂ) + b))
  have ha : 0 < a := Nat.pos_of_ne_zero fun h ↦ by simp [h] at i; exact Fin.elim0 i
  have hb : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at j; exact Fin.elim0 j
  have hN0 : (d.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.hn.ne'
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hab0 : (a : ℂ) + b ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hsum := (sigma_product_coefficient e a b i j k.val).mul_right (Complex.exp Q)⁻¹
  have hval : TauCeti.twistedFourierCoeff 0
      (fun z ↦ (sigma e a i).val z * (sigma e b j).val z) k.val * (Complex.exp Q)⁻¹ =
      productCoeff e a b i j k := by
    unfold productCoeff
    dsimp only
    rw [TauCeti.thetaSectionsBasis_repr_apply, div_eq_mul_inv]
  rw [hval] at hsum
  change HasSum (starTerm d u a b i j k.val) (conj (productCoeff e a b i j k))
  refine (Complex.hasSum_conj'.mpr hsum).congr_fun fun p ↦ ?_
  have hκ : conj kappa = -kappa := by
    simp only [kappa, map_mul, map_ofNat, conj_ofReal, conj_I, mul_neg]
  have hQ : conj Q = -kappa * u * K ^ 2 / (2 * d.n * ((a : ℂ) + b)) := by
    simp only [Q, e, K, map_div₀, map_pow, map_mul, map_add, hκ, conj_conj, map_natCast, map_ofNat]
  by_cases hp : p % (↑(d.n * a) : ℤ) = i.val ∧
      (k.val - p : ℤ) % (↑(d.n * b) : ℤ) = j.val
  · simp only [thetaTerm, starTerm, e, hp.1, hp.2, and_self, ↓reduceIte, mul_zero, add_zero]
    rw [← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_conj]
    simp only [map_add, map_neg, map_div₀, map_mul, map_pow, hκ, conj_conj,
      map_natCast, map_intCast, map_ofNat, hQ]
    congr 1
    push_cast
    symm
    change -(kappa) * (u * (p : ℂ) ^ 2 / (2 * d.n * a)) +
        -(kappa) * (u * (K - (p : ℂ)) ^ 2 / (2 * d.n * b)) +
        -(-(kappa) * u * K ^ 2 / (2 * d.n * ((a : ℂ) + b))) =
      -kappa * u * (((a : ℂ) + b) * p - a * K) ^ 2 /
        (2 * d.n * a * b * ((a : ℂ) + b))
    have hexponent := product_exponent d.n a b p K hN0 ha0 hb0 hab0
    calc
      _ = -kappa * u * ((p : ℂ) ^ 2 / (2 * d.n * a) + (K - (p : ℂ)) ^ 2 / (2 * d.n * b) -
          K ^ 2 / (2 * d.n * ((a : ℂ) + b))) := by
        rw [mul_sub, mul_add]
        ring
      _ = _ := by rw [hexponent]; ring
  · by_cases hi : p % (↑(d.n * a) : ℤ) = i.val
    · have hj : ¬ (k.val - p : ℤ) % (↑(d.n * b) : ℤ) = j.val := fun h ↦ hp ⟨hi, h⟩
      simp only [thetaTerm, starTerm, e, hi, hj, and_false, ↓reduceIte, mul_zero, zero_mul,
        map_zero]
    · simp only [thetaTerm, starTerm, e, hi, false_and, ↓reduceIte, zero_mul, map_zero]

end EllipticNeighborhoods
