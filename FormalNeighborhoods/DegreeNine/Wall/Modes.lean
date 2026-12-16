module

public import FormalNeighborhoods.DegreeNine.Analytic.Difference
public import FormalNeighborhoods.Theta.Product
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Fourier modes of deck maps and wall flows

On coefficients, the pole bracket is a weighted convolution and the deck
map shifts the elliptic Fourier index. These formulas identify the Fourier
modes of the polar obstruction with a convolution over complementary heights.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods LaurentDifference Filter Function MeasureTheory
open scoped Interval Topology

/-- Extract a mode from a normally summable expansion in the periodic
variable, allowing several terms to carry the same mode. -/
theorem hasSum_twistedFourierCoeff {ι : Type*} [Countable ι] (r : ι → ℂ) (mode : ι → ℤ)
    {f : ℂ → ℂ} (hr : Summable fun i ↦ ‖r i‖)
    (hf : ∀ t : ℝ, HasSum (fun i ↦ r i * Complex.exp (kappa * (mode i : ℂ) * t)) (f t))
    (k : ℤ) :
    HasSum (fun i ↦ if mode i = k then r i else 0) (TauCeti.twistedFourierCoeff 0 f k) := by
  let F (i : ι) : C(ℝ, ℂ) := ⟨fun t ↦ r i * Complex.exp (kappa * ((mode i-k : ℤ) : ℂ) * t), by fun_prop⟩
  have hnorm (i : ι) (t : ℝ) : ‖F i t‖ = ‖r i‖ := by
    change ‖r i * Complex.exp (kappa * ((mode i-k : ℤ) : ℂ) * t)‖ = _
    rw [norm_mul, norm_exp_integer_frequency, mul_one]
  have hn : Summable (fun i ↦
      ‖(F i).restrict (⟨[[(0 : ℝ), 1]], isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) :=
    hr.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦
      (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ by
        simp only [ContinuousMap.restrict_apply, hnorm, le_rfl]
  have ht (t : ℝ) : (∑' i, F i t) = Complex.exp (-kappa * (k : ℂ) * t) * f t := by
    refine ((hf t).mul_left _ |>.congr_fun fun i ↦ ?_).tsum_eq
    symm
    change Complex.exp (-kappa * (k : ℂ) * t) * (r i * Complex.exp (kappa * (mode i : ℂ) * t)) = _
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hInt := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hn
  have hID : (∫ t in (0 : ℝ)..1, ∑' i, F i t) = TauCeti.twistedFourierCoeff 0 f k := by
    rw [TauCeti.twistedFourierCoeff_eq_integral]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [ht]
    simp [kappa]
  rw [hID] at hInt
  refine hInt.congr_fun fun i ↦ ?_
  symm
  change (∫ t in (0 : ℝ)..1, r i * Complex.exp (kappa * ((mode i-k : ℤ) : ℂ) * t)) = _
  rw [intervalIntegral.integral_const_mul, integral_exp_integer_frequency]
  simp only [sub_eq_zero]
  split_ifs <;> simp

theorem hasSum_fourier_mul {r s : ℤ → ℂ} {f g : ℂ → ℂ} (hr : Summable fun p ↦ ‖r p‖)
    (hs : Summable fun p ↦ ‖s p‖)
    (hf : ∀ t : ℝ, HasSum (fun p ↦ r p * Complex.exp (kappa * (p : ℂ) * t)) (f t))
    (hg : ∀ t : ℝ, HasSum (fun p ↦ s p * Complex.exp (kappa * (p : ℂ) * t)) (g t))
    (k : ℤ) :
    HasSum (fun p ↦ r p * s (k-p)) (TauCeti.twistedFourierCoeff 0 (fun z ↦ f z*g z) k) := by
  let amp (p : ℤ × ℤ) := r p.1 * s p.2
  have hA : Summable (fun p : ℤ × ℤ ↦ ‖amp p‖) := by
    simp only [amp, norm_mul]
    exact summable_mul_of_summable_norm (f := fun p ↦ ‖r p‖) (g := fun p ↦ ‖s p‖)
      (by simpa using hr) (by simpa using hs)
  have hF (t : ℝ) : HasSum (fun p : ℤ × ℤ ↦ amp p * Complex.exp (kappa * ((p.1+p.2 : ℤ) : ℂ) * t))
      (f t * g t) := by
    have hprod : Summable (fun p : ℤ × ℤ ↦ (r p.1 * Complex.exp (kappa * p.1 * t)) *
        (s p.2 * Complex.exp (kappa * p.2 * t))) := by
      apply summable_mul_of_summable_norm
        (f := fun p : ℤ ↦ r p * Complex.exp (kappa * p * t))
        (g := fun p : ℤ ↦ s p * Complex.exp (kappa * p * t)) <;>
        simp only [norm_mul, norm_exp_integer_frequency, mul_one]
      · exact hr
      · exact hs
    refine ((hf t).mul (hg t) hprod).congr_fun fun p ↦ ?_
    dsimp [amp]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have H := hasSum_twistedFourierCoeff amp (fun p : ℤ × ℤ ↦ p.1+p.2) (f := fun z ↦ f z*g z) hA hF k
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    ⟨fun p ↦ (p.1, p.2-p.1), fun p ↦ (p.1, p.1+p.2),
      by intro p; simp, by intro p; simp⟩
  refine (e.hasSum_iff.mpr H).prod_fiberwise fun p ↦ ?_
  refine (hasSum_ite_eq k (r p * s (k-p))).congr_fun fun q ↦ ?_
  symm
  change (if q = k then r p*s (k-p) else 0) =
    (if p+(q-p) = k then r p*s (q-p) else 0)
  rw [add_sub_cancel]
  split_ifs with h
  · rw [h]
  · rfl

private theorem kappa_ne_zero : kappa ≠ 0 := by
  unfold kappa
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

private theorem norm_intCast_le_two_pow (p : ℤ) : ‖(p : ℂ)‖ ≤ (2 : ℝ)^p.natAbs := by
  have hN (n : ℕ) : n ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have : 0 < (2 : ℕ)^n := by positivity
      omega
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast hN p.natAbs

private theorem norm_fourier_weight_summable {r : ℤ → ℂ} (hr : LaurentSummable r) :
    Summable fun p : ℤ ↦ ‖(p : ℂ) * r p‖ := by
  refine (hr 2 (by norm_num)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_intCast_le_two_pow p) (norm_nonneg _)

/-- The operator ((2pi i)^{-1}partial_z) multiplies the (p)-th Fourier
coefficient by (p). -/
theorem hasSum_fourier_poleDerivative {r : ℤ → ℂ} {f : ℂ → ℂ}
    (hr : LaurentSummable r) (hf : Differentiable ℂ f)
    (hRep : ∀ t : ℝ, HasSum (fun p ↦ r p * Complex.exp (kappa * (p : ℂ) * t)) (f t))
    (t : ℝ) :
    HasSum (fun p : ℤ ↦ (p : ℂ) * r p * Complex.exp (kappa * (p : ℂ) * t))
      (poleDerivative f t) := by
  let F (p : ℤ) (x : ℝ) := r p * Complex.exp (kappa * (p : ℂ) * x)
  let G (p : ℤ) (x : ℝ) := kappa * (p : ℂ) * r p * Complex.exp (kappa * (p : ℂ) * x)
  let u (p : ℤ) := ‖kappa‖ * (‖r p‖ * (2 : ℝ)^p.natAbs)
  have hu : Summable u := (hr 2 (by norm_num)).mul_left _
  have hb (p : ℤ) (x : ℝ) : ‖G p x‖ ≤ u p := by
    simp only [G, norm_mul, norm_exp_integer_frequency, mul_one]
    calc
      _ = ‖kappa‖ * (‖(p : ℂ)‖ * ‖r p‖) := by ring
      _ ≤ u p := by
        dsimp [u]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (norm_intCast_le_two_pow p) (norm_nonneg _)).trans_eq (mul_comm _ _))
          (norm_nonneg _)
  have hFG (p : ℤ) (x : ℝ) : HasDerivAt (F p) (G p x) x := by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (kappa*(p : ℂ))).cexp).const_mul (r p)
    convert h using 1 <;> simp only [F, G, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
    ring
  have hd := hasDerivAt_tsum hu hFG hb ((hRep 0).summable) t
  have hSum : (fun x : ℝ ↦ ∑' p, F p x) = fun x : ℝ ↦ f x := funext fun x ↦ (hRep x).tsum_eq
  rw [hSum] at hd
  have hTarget := (hf t).hasDerivAt.scomp t Complex.ofRealCLM.hasDerivAt
  have hEq : (∑' p, G p t) = deriv f t := by
    simpa only [smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using hd.unique hTarget
  have hg := hu.of_nonneg_of_le (fun p ↦ norm_nonneg (G p t)) (fun p ↦ hb p t)
  have hh := hg.of_norm.hasSum.mul_left (kappa⁻¹)
  rw [hEq] at hh
  unfold poleDerivative
  rw [div_eq_mul_inv, mul_comm]
  refine hh.congr_fun fun p ↦ ?_
  symm
  change kappa⁻¹ * (kappa * (p : ℂ) * r p * Complex.exp (kappa * (p : ℂ) * t)) = _
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ kappa_ne_zero, one_mul]

theorem positive_mode_eq_twistedFourierCoeff {f : ℂ → ℂ} (hf : Periodic f 1) (p : ℤ) :
    periodicLaurentCoeff f (-p) = TauCeti.twistedFourierCoeff 0 f p := by
  rw [periodicLaurentCoeff_eq_integral hf, TauCeti.twistedFourierCoeff_eq_integral]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Int.cast_neg, Complex.ofReal_zero, add_zero, kappa]
  congr 2
  ring

/-- The Fourier modes of an entire periodic coefficient form an absolutely summable family at
each point. -/
theorem fourier_modes_summable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hPer : Periodic f 1) :
    LaurentSummable (TauCeti.twistedFourierCoeff 0 f) := by
  intro B hB
  have H : Summable (fun p : ℤ ↦ ‖periodicLaurentCoeff f (-p)‖ * B^(-p).natAbs) :=
    ((periodicLaurentCoeff_summable hf hPer) B hB).comp_injective (i := fun p : ℤ ↦ -p) neg_injective
  simpa only [positive_mode_eq_twistedFourierCoeff hPer, Int.natAbs_neg] using H

/-- The Fourier modes sum to the original entire periodic coefficient. -/
theorem hasSum_periodic_fourier_modes {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hPer : Periodic f 1)
    (z : ℂ) : HasSum (fun p : ℤ ↦ TauCeti.twistedFourierCoeff 0 f p *
      Complex.exp (kappa * (p : ℂ) * z)) (f z) := by
  let F := periodicLaurentCoeff f
  have h := ((periodicLaurentCoeff_summable hf hPer).summable_at
    (Complex.exp_ne_zero (kappa*z))).hasSum
  change HasSum (fun p : ℤ ↦ F p * Complex.exp (kappa*z)^(-p)) (laurentSum F (Complex.exp (kappa*z))) at h
  rw [periodicLaurentCoeff_sum hf hPer] at h
  refine ((Equiv.neg ℤ).hasSum_iff.mpr h).congr_fun fun p ↦ ?_
  change _ = F (-p) * Complex.exp (kappa*z)^(-(-p))
  dsimp [F]
  rw [neg_neg, ← Complex.exp_intCast_mul, positive_mode_eq_twistedFourierCoeff hPer]
  congr 2
  ring

/-- The Fourier coefficient of a product is the convolution of the two periodic Fourier
coefficient sequences. -/
theorem hasSum_periodic_fourier_mul {f g : ℂ → ℂ}
    (hF : Differentiable ℂ f) (hG : Differentiable ℂ g)
    (hp : Periodic f 1) (hq : Periodic g 1) (k : ℤ) :
    HasSum (fun p ↦ TauCeti.twistedFourierCoeff 0 f p * TauCeti.twistedFourierCoeff 0 g (k-p))
      (TauCeti.twistedFourierCoeff 0 (fun z ↦ f z*g z) k) :=
  hasSum_fourier_mul (summable_norm_iff.mpr (fourier_modes_summable hF hp).summable)
    (summable_norm_iff.mpr (fourier_modes_summable hG hq).summable)
    (fun z ↦ hasSum_periodic_fourier_modes hF hp z)
    (fun z ↦ hasSum_periodic_fourier_modes hG hq z) k

theorem FourierCoeff_poleDerivative {f : ℂ → ℂ}
    (hF : Differentiable ℂ f) (hp : Periodic f 1) (k : ℤ) :
    TauCeti.twistedFourierCoeff 0 (poleDerivative f) k =
      (k : ℂ) * TauCeti.twistedFourierCoeff 0 f k := by
  let r := TauCeti.twistedFourierCoeff 0 f
  have hr := fourier_modes_summable hF hp
  have h := hasSum_twistedFourierCoeff (fun p : ℤ ↦ (p : ℂ)*r p) id (norm_fourier_weight_summable hr)
    (hasSum_fourier_poleDerivative hr hF (fun z ↦ hasSum_periodic_fourier_modes hF hp z)) k
  refine h.unique ((hasSum_ite_eq k ((k : ℂ)*r k)).congr_fun fun p ↦ ?_)
  simp only [id_eq]
  split_ifs with hpk <;> simp [hpk]

theorem FourierCoeff_mul_exponential (f : ℂ → ℂ) (p q : ℤ) :
    TauCeti.twistedFourierCoeff 0 (fun z ↦ Complex.exp (kappa*(q : ℂ)*z)*f z) p =
      TauCeti.twistedFourierCoeff 0 f (p-q) := by
  rw [TauCeti.twistedFourierCoeff_eq_integral, TauCeti.twistedFourierCoeff_eq_integral]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [← mul_assoc, ← Complex.exp_add, Complex.ofReal_zero, add_zero, kappa]
  congr 2
  push_cast
  ring

theorem FourierCoeff_sub {f g : ℂ → ℂ} (hF : Continuous f) (hG : Continuous g) (p : ℤ) :
    TauCeti.twistedFourierCoeff 0 (f-g) p =
      TauCeti.twistedFourierCoeff 0 f p - TauCeti.twistedFourierCoeff 0 g p := by
  rw [sub_eq_add_neg, TauCeti.twistedFourierCoeff_add
    ((hF.comp Complex.continuous_ofReal).intervalIntegrable _ _)
    ((hG.neg.comp Complex.continuous_ofReal).intervalIntegrable _ _)]
  have he : -g = (-1 : ℂ) • g := by simp
  rw [he, TauCeti.twistedFourierCoeff_smul, neg_mul, one_mul, sub_eq_add_neg]

theorem sigma_fourier_mode (d : Data) (a : ℕ) (i : Fin (d.n*a)) (p : ℤ) :
    TauCeti.twistedFourierCoeff 0 (sigma d a i).val p = thetaTerm d a i 0 p := by
  have h := hasSum_twistedFourierCoeff (thetaTerm d a i 0) id
    (f := (sigma d a i).val) (summable_norm_iff.mpr (sigma_hasSum d a i 0).summable)
    (fun t ↦ (sigma_hasSum d a i t).congr_fun fun k ↦ (thetaTerm_eq_amplitude d a i (t : ℂ) k).symm) p
  refine h.unique ((hasSum_ite_eq p (thetaTerm d a i 0 p)).congr_fun fun k ↦ ?_)
  simp only [id_eq]
  split_ifs with hk <;> simp [hk]

private theorem sigma_modes (d : Data) (a : ℕ) (i : Fin (d.n*a)) :
    LaurentSummable (thetaTerm d a i 0) := by
  obtain ⟨hd, hp, _⟩ := TauCeti.mem_thetaSections_iff.mp (sigma d a i).property
  have hper : Periodic (sigma d a i).val 1 := by simpa using hp
  have hℓ := periodicLaurentCoeff_summable hd hper
  have he (p : ℤ) : thetaTerm d a i 0 p = periodicLaurentCoeff (sigma d a i).val (-p) := by
    rw [positive_mode_eq_twistedFourierCoeff hper, sigma_fourier_mode d a i p]
  intro B hB
  have H : Summable (fun p : ℤ ↦ ‖periodicLaurentCoeff (sigma d a i).val (-p)‖ * B^(-p).natAbs) :=
    (hℓ B hB).comp_injective (i := fun p : ℤ ↦ -p) neg_injective
  simpa only [he, Int.natAbs_neg] using H

/-- In the normalized basis, the bracket has the Fourier convolution
weighted by the alternating product of the two modes and their levels. -/
theorem sigma_bracket_coefficient (d : Data) (a b : ℕ)
    (i : Fin (d.n*a)) (j : Fin (d.n*b)) (k : ℤ) :
    HasSum (fun p : ℤ ↦ ((b : ℂ)*(p : ℂ)-(a : ℂ)*((k-p : ℤ) : ℂ)) *
      (thetaTerm d a i 0 p * thetaTerm d b j 0 (k-p)))
      (TauCeti.twistedFourierCoeff 0 (bracket a b (sigma d a i).val (sigma d b j).val) k) := by
  let f := (sigma d a i).val
  let g := (sigma d b j).val
  let r := thetaTerm d a i 0
  let s := thetaTerm d b j 0
  have hf : Differentiable ℂ f := (TauCeti.mem_thetaSections_iff.mp (sigma d a i).property).1
  have hg : Differentiable ℂ g := (TauCeti.mem_thetaSections_iff.mp (sigma d b j).property).1
  have hr := sigma_modes d a i
  have hs := sigma_modes d b j
  have hRep (n : ℕ) (l : Fin (d.n*n)) (t : ℝ) :
      HasSum (fun p : ℤ ↦ thetaTerm d n l 0 p * Complex.exp (kappa * p * t)) ((sigma d n l).val t) :=
    (sigma_hasSum d n l t).congr_fun fun p ↦ (thetaTerm_eq_amplitude _ _ _ _ _).symm
  have hL := hasSum_fourier_mul (norm_fourier_weight_summable hr)
    (summable_norm_iff.mpr hs.summable) (hasSum_fourier_poleDerivative hr hf (hRep _ _)) (hRep b j) k
  have hR := hasSum_fourier_mul (summable_norm_iff.mpr hr.summable)
    (norm_fourier_weight_summable hs) (hRep a i) (hasSum_fourier_poleDerivative hs hg (hRep _ _)) k
  let F : ℂ → ℂ := fun z ↦ poleDerivative f z*g z
  let G : ℂ → ℂ := fun z ↦ f z*poleDerivative g z
  have hB : bracket a b (sigma d a i).val (sigma d b j).val = (b : ℂ) • F + (-(a : ℂ)) • G := by
    funext z
    simp only [bracket, F, G, poleDerivative, f, g, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    change _ / kappa = _
    ring
  have hDc (u : ℂ → ℂ) (hu : Differentiable ℂ u) : Continuous (poleDerivative u) :=
    continuous_iff_continuousAt.mpr fun z ↦ ((hu.analyticAt z).deriv.continuousAt).div_const _
  have hF : Continuous ((b : ℂ) • F) := ((hDc f hf).mul hg.continuous).const_smul _
  have hG : Continuous ((-(a : ℂ)) • G) := (hf.continuous.mul (hDc g hg)).const_smul _
  rw [hB, TauCeti.twistedFourierCoeff_add ((hF.comp Complex.continuous_ofReal).intervalIntegrable _ _)
    ((hG.comp Complex.continuous_ofReal).intervalIntegrable _ _), TauCeti.twistedFourierCoeff_smul,
    TauCeti.twistedFourierCoeff_smul]
  refine ((hL.mul_left (b : ℂ)).add (hR.mul_left (-(a : ℂ)))).congr_fun fun p ↦ ?_
  ring

private theorem FourierCoeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) (k : ℤ) :
    TauCeti.twistedFourierCoeff 0 (∑ i ∈ s, f i) k =
      ∑ i ∈ s, TauCeti.twistedFourierCoeff 0 (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TauCeti.twistedFourierCoeff_eq_integral]
  | insert j s hj ih =>
    have hJ := ((hf j (Finset.mem_insert_self _ _)).comp Complex.continuous_ofReal).intervalIntegrable
      (μ := volume) 0 1
    have hS (i : ι) (hi : i ∈ s) := hf i (Finset.mem_insert_of_mem hi)
    have hI : IntervalIntegrable (fun t : ℝ ↦ (∑ i ∈ s, f i) t) volume 0 1 := by
      convert IntervalIntegrable.sum s (f := fun i t ↦ f i t)
        (fun i hi ↦ ((hS i hi).comp Complex.continuous_ofReal).intervalIntegrable
          (μ := volume) 0 1) using 1
      funext t
      simp only [Finset.sum_apply]
    rw [Finset.sum_insert hj, Finset.sum_insert hj, TauCeti.twistedFourierCoeff_add hJ
      hI, ih hS]

/-- The obstruction is a sum of scalar convolutions in complementary normal
degrees. Each convolution only pairs opposite elliptic Fourier modes. -/
theorem obstruction_eq_fourier_convolution {τ : ℂ} (hτ : 0 < τ.im)
    (w : Walls) (a m : ℕ) {U V : Series} (eU : Entire U) (pU : PeriodicSeries U)
    (eV : Entire V) (pV : PeriodicSeries V) :
    obstruction τ w a m U V =
      ∑ j ∈ Finset.HasAntidiagonal.antidiagonal m, ∑' p : ℤ,
        TauCeti.twistedFourierCoeff 0 (PowerSeries.coeff j.1 (step τ w a m U-U)) p *
          TauCeti.twistedFourierCoeff 0 (PowerSeries.coeff j.2 V) (-p) := by
  let F := step τ w a m U - U
  have eF : Entire F := by
    change Entire (step τ w a m U - U)
    rw [step_eq τ hτ]
    exact (eU.poleStandardStep (d := data τ hτ) w (slopes m) a).sub eU
  have pF : PeriodicSeries F := by
    change PeriodicSeries (step τ w a m U - U)
    rw [step_eq τ hτ]
    exact (pU.poleStandardStep (d := data τ hτ) w (slopes m) a).sub pU
  change TauCeti.twistedFourierCoeff 0 (PowerSeries.coeff m (F*V)) 0 = _
  rw [PowerSeries.coeff_mul, FourierCoeff_finset_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := hasSum_periodic_fourier_mul
      (fun z ↦ (eF j.1 z).differentiableAt) (fun z ↦ (eV j.2 z).differentiableAt) (pF j.1) (pV j.2) 0
    change TauCeti.twistedFourierCoeff 0
        (fun z ↦ PowerSeries.coeff j.1 F z * PowerSeries.coeff j.2 V z) 0 =
      ∑' p : ℤ, TauCeti.twistedFourierCoeff 0 (PowerSeries.coeff j.1 F) p *
        TauCeti.twistedFourierCoeff 0 (PowerSeries.coeff j.2 V) (-p)
    simpa only [zero_sub] using h.tsum_eq.symm
  · intro j _
    exact (continuous_iff_continuousAt.mpr fun z ↦ (eF j.1 z).continuousAt).mul
      (continuous_iff_continuousAt.mpr fun z ↦ (eV j.2 z).continuousAt)

private theorem wall_coeff_exponential (τ : ℂ) (w : Walls) (s : ℚ) (j : ℕ) :
    PowerSeries.coeff j (wall τ w s) = fun z ↦
      PowerSeries.coeff j (wall τ w s) 0 * Complex.exp (kappa * (-⌊s*j⌋ : ℤ) * z) := by
  funext z
  simp only [wall, PowerSeries.coeff_mk, mul_zero, add_zero]
  split_ifs
  · simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    conv_rhs => rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    unfold kappa
    ring
  · rw [zero_mul]

private theorem poleDerivative_wall_coeff (τ : ℂ) (w : Walls) (s : ℚ) (j : ℕ) (z : ℂ) :
    poleDerivative (PowerSeries.coeff j (wall τ w s)) z =
      (-⌊s*j⌋ : ℤ) * PowerSeries.coeff j (wall τ w s) 0 * Complex.exp (kappa * (-⌊s*j⌋ : ℤ) * z) := by
  let l := (-⌊s*j⌋ : ℤ)
  let c := PowerSeries.coeff j (wall τ w s) 0
  have hDer : HasDerivAt (fun z : ℂ ↦ c * Complex.exp (kappa*(l : ℂ)*z))
      (c * (Complex.exp (kappa*(l : ℂ)*z) * (kappa*(l : ℂ)))) z := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id z).const_mul (kappa*(l : ℂ))).cexp.const_mul c)
  unfold poleDerivative
  conv_lhs => arg 1; arg 1; rw [wall_coeff_exponential]
  rw [hDer.deriv]
  change _ = (l : ℂ)*c*Complex.exp (kappa*(l : ℂ)*z)
  field_simp [kappa_ne_zero]

private theorem FourierCoeff_linear_poleDerivative {f : ℂ → ℂ}
    (hF : Differentiable ℂ f) (pF : Periodic f 1) (c d : ℂ) (p : ℤ) :
    TauCeti.twistedFourierCoeff 0 (fun z ↦ c*poleDerivative f z+d*f z) p =
      (c*(p : ℂ)+d)*TauCeti.twistedFourierCoeff 0 f p := by
  change TauCeti.twistedFourierCoeff 0 ((c • poleDerivative f) + (d • f)) p = _
  have hD : Continuous (poleDerivative f) := continuous_iff_continuousAt.mpr fun z ↦
    ((hF.analyticAt z).deriv.continuousAt).div_const _
  rw [TauCeti.twistedFourierCoeff_add (((hD.const_smul c).comp Complex.continuous_ofReal).intervalIntegrable _ _)
    (((hF.continuous.const_smul d).comp Complex.continuous_ofReal).intervalIntegrable _ _),
    TauCeti.twistedFourierCoeff_smul, TauCeti.twistedFourierCoeff_smul, FourierCoeff_poleDerivative hF pF]
  ring

/-- In the mode expansion, the action of a wall of height (h) and mode
(ell) increases normal degree by (h) and sends the input mode (p+ell)
to the output mode (p). -/
theorem FourierCoeff_ad_wall (τ : ℂ) (w : Walls) (s : ℚ) (a m : ℕ) (p : ℤ)
    {U : Series} (eU : Entire U) (pU : PeriodicSeries U) :
    TauCeti.twistedFourierCoeff 0
      (PowerSeries.coeff m (WallConstantTerm.ad poleDerivative a (wall τ w s) U)) p =
      ∑ j ∈ Finset.HasAntidiagonal.antidiagonal m,
        let l : ℤ := ⌊s*j.1⌋
        let c := PowerSeries.coeff j.1 (wall τ w s) 0
        c * (((j.1 : ℂ)*((p+l : ℤ) : ℂ)+(l : ℂ)*((j.2 : ℂ)-a)) *
          TauCeti.twistedFourierCoeff 0 (PowerSeries.coeff j.2 U) (p+l)) := by
  let H := wall τ w s
  let T (j : ℕ × ℕ) (z : ℂ) :=
    PowerSeries.coeff j.1 H 0 * (Complex.exp (kappa * (-⌊s*j.1⌋ : ℤ) * z) *
      ((j.1 : ℂ)*poleDerivative (PowerSeries.coeff j.2 U) z +
        ((⌊s*j.1⌋ : ℤ) : ℂ)*((j.2 : ℂ)-a)*PowerSeries.coeff j.2 U z))
  have hT : PowerSeries.coeff m (WallConstantTerm.ad poleDerivative a H U) =
      ∑ j ∈ Finset.HasAntidiagonal.antidiagonal m, T j := by
    funext z
    rw [coeff_ad_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hW := congrFun (wall_coeff_exponential τ w s j.1) z
    change PowerSeries.coeff j.1 H z = _ at hW
    have hD := poleDerivative_wall_coeff τ w s j.1 z
    change poleDerivative (PowerSeries.coeff j.1 H) z = _ at hD
    rw [hW, hD]
    simp only [T, Int.cast_neg]
    ring
  rw [hT, FourierCoeff_finset_sum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change TauCeti.twistedFourierCoeff 0 (PowerSeries.coeff j.1 H 0 •
      (fun z ↦ Complex.exp (kappa * (-⌊s*j.1⌋ : ℤ) * z) *
        ((j.1 : ℂ)*poleDerivative (PowerSeries.coeff j.2 U) z +
          ((⌊s*j.1⌋ : ℤ) : ℂ)*((j.2 : ℂ)-a)*PowerSeries.coeff j.2 U z))) p = _
    rw [TauCeti.twistedFourierCoeff_smul, FourierCoeff_mul_exponential, sub_neg_eq_add,
      FourierCoeff_linear_poleDerivative (fun z ↦ (eU j.2 z).differentiableAt) (pU j.2)]
  · intro j _
    have hd : Continuous (poleDerivative (PowerSeries.coeff j.2 U)) :=
      continuous_iff_continuousAt.mpr fun z ↦ ((eU j.2 z).deriv.continuousAt).div_const _
    have hu : Continuous (PowerSeries.coeff j.2 U) :=
      continuous_iff_continuousAt.mpr fun z ↦ (eU j.2 z).continuousAt
    unfold T
    fun_prop

/-- One application of the wall Hamiltonian in the two integer indices
used by the coefficient calculation. -/
def wallModeAction (τ : ℂ) (w : Walls) (s : ℚ) (a : ℕ) (c : ℕ → ℤ → ℂ) :
    ℕ → ℤ → ℂ := fun m p ↦
  ∑ j ∈ Finset.HasAntidiagonal.antidiagonal m,
    let l : ℤ := ⌊s*j.1⌋
    let wj := PowerSeries.coeff j.1 (wall τ w s) 0
    wj * (((j.1 : ℂ)*((p+l : ℤ) : ℂ)+(l : ℂ)*((j.2 : ℂ)-a)) * c j.2 (p+l))

/-- The modal recurrence for a wall flow has only finitely many iterates in
each specified normal degree, with the exponential weights (1/i!). -/
theorem FourierCoeff_flow_wall (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (s : ℚ) (a m : ℕ) (p : ℤ)
    {U : Series} (eU : Entire U) (pU : PeriodicSeries U) :
    TauCeti.twistedFourierCoeff 0
      (PowerSeries.coeff m (flow a (wall τ w s) U)) p =
      ∑ i ∈ Finset.range (m+1), (i.factorial : ℂ)⁻¹ *
        ((wallModeAction τ w s a)^[i] (fun j k ↦
          TauCeti.twistedFourierCoeff 0 (PowerSeries.coeff j U) k)) m p := by
  let H := wall τ w s
  let D := WallConstantTerm.ad poleDerivative a H
  let F (V : Series) (j : ℕ) (k : ℤ) := TauCeti.twistedFourierCoeff 0 (PowerSeries.coeff j V) k
  have eH : Entire H := by
    change Entire (wall τ w s)
    rw [wall_eq τ hτ]
    exact entire_wall (d := data τ hτ) w s
  have pH : PeriodicSeries H := by
    change PeriodicSeries (wall τ w s)
    rw [wall_eq τ hτ]
    exact periodic_wall (d := data τ hτ) w s
  have eIter (i : ℕ) : Entire (D^[i] U) := eH.iterate_ad eU a i
  have pIter (i : ℕ) : PeriodicSeries (D^[i] U) := by
    induction i with
    | zero => exact pU
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact pH.adPole ih a
  have hIter (i : ℕ) : F (D^[i] U) = (wallModeAction τ w s a)^[i] (F U) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      funext j k
      exact FourierCoeff_ad_wall τ w s a j k (eIter i) (pIter i)
  rw [flow_eq]
  change TauCeti.twistedFourierCoeff 0
    (PowerSeries.coeff m (FormalNeighborhoods.flow poleDerivative a H U)) p = _
  rw [WallConstantTerm.coeff_flow, FourierCoeff_finset_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he : (((i.factorial : ℚ)⁻¹ : ℚ) : ℂ) = (i.factorial : ℂ)⁻¹ := by push_cast; rfl
    rw [← Rat.cast_smul_eq_qsmul ℂ, he, TauCeti.twistedFourierCoeff_smul]
    exact congrArg (fun c : ℕ → ℤ → ℂ ↦ (i.factorial : ℂ)⁻¹ * c m p) (hIter i)
  · intro i _
    have he : (((i.factorial : ℚ)⁻¹ : ℚ) : ℂ) = (i.factorial : ℂ)⁻¹ := by push_cast; rfl
    rw [← Rat.cast_smul_eq_qsmul ℂ, he]
    exact (continuous_iff_continuousAt.mpr fun z ↦ (eIter i m z).continuousAt).const_smul _

/-- The deck operation shifts the elliptic mode by the signed residual
normal degree and multiplies it by a single Gaussian-ratio monomial. -/
theorem FourierCoeff_deckNumerator {τ : ℂ} (hτ : 0 < τ.im) (a j : ℕ) (p : ℤ)
    {U : Series} (eU : Entire U) (pU : PeriodicSeries U) :
    TauCeti.twistedFourierCoeff 0 (PowerSeries.coeff j (deckNumerator (data τ hτ) a U)) p =
      Complex.exp (kappa*τ*((p : ℂ)+9*((j : ℂ)-a)/2)) *
        TauCeti.twistedFourierCoeff 0 (PowerSeries.coeff j U) (p+9*((j : ℤ)-a)) := by
  let d := data τ hτ
  let f := PowerSeries.coeff j U
  let F := PowerSeries.coeff j (deckNumerator d a U)
  let N : ℤ := 9*((j : ℤ)-a)
  let r := TauCeti.twistedFourierCoeff 0 f
  let c (q : ℤ) := r q * Complex.exp (kappa*τ*((q : ℂ)-(N : ℂ)/2))
  let mode (q : ℤ) := q-N
  have hCoeff (z : ℂ) : F z = Complex.exp (-kappa * (N : ℂ) * (z+τ/2)) * f (z+τ) := by
    change PowerSeries.coeff j (deckNumerator d a U) z = _
    rw [deckNumerator, PowerSeries.coeff_mk, Data.factor, TauCeti.thetaFactor_zero_one,
      ← Complex.exp_neg, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 2
    simp only [d, Complex.ofReal_zero, mul_zero, zero_sub, Int.cast_natCast, kappa, N]
    push_cast
    ring
  have hRep (t : ℝ) : HasSum (fun q : ℤ ↦ c q * Complex.exp (kappa * (mode q : ℂ) * (t : ℂ))) (F t) := by
    rw [hCoeff]
    refine ((hasSum_periodic_fourier_modes (fun z ↦ (eU j z).differentiableAt) (pU j)
      ((t : ℂ)+τ)).mul_left (Complex.exp (-kappa * (N : ℂ) * ((t : ℂ)+τ/2)))).congr_fun fun q ↦ ?_
    change (r q * Complex.exp (kappa*τ*((q : ℂ)-(N : ℂ)/2))) *
        Complex.exp (kappa * ((q-N : ℤ) : ℂ) * t) =
      Complex.exp (-kappa * (N : ℂ) * ((t : ℂ)+τ/2)) *
        (r q * Complex.exp (kappa * (q : ℂ) * ((t : ℂ)+τ)))
    rw [mul_left_comm _ (r q), mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hc : Summable (fun q ↦ ‖c q‖) := by
    apply summable_norm_iff.mpr
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using (hRep 0).summable
  have hM := hasSum_twistedFourierCoeff c mode hc hRep p
  have he : TauCeti.twistedFourierCoeff 0 F p = c (p+N) := by
    refine hM.unique ((hasSum_ite_eq (p+N) (c (p+N))).congr_fun fun q ↦ ?_)
    have hMode : mode q = p ↔ q = p+N := by dsimp [mode]; omega
    simp only [hMode]
    split_ifs with hq <;> simp [hq]
  change TauCeti.twistedFourierCoeff 0 F p = _ * r (p+N)
  rw [he]
  unfold c N
  push_cast
  rw [mul_comm]
  congr 2
  ring

end DegreeNine
