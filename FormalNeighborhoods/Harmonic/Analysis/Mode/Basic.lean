module

public import FormalNeighborhoods.Harmonic.Analysis.GaussianMass
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! Gaussian Fourier modes at a fixed positive height. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

/-- The coefficient of the mode indexed by `p`, with the normal monomial omitted. -/
def mode (d : Data) (m : ℕ) (p : ℤ) (s : ℝ) (u x : ℂ) : ℂ :=
  let D : ℝ := d.n * m
  Complex.exp (-kappa * d.τ * (p : ℂ) ^ 2 / (2 * D)) * x ^ (-p) *
    rho D d.τ u (s + (p : ℝ) / D)

/-- The logarithmic derivative in the multiplicative coordinate. -/
def logarithmicDeriv (f : ℂ → ℂ) (x : ℂ) : ℂ := x * deriv f x

theorem logarithmicDeriv_mode_mul (d : Data) (m : ℕ) (p : ℤ) (s : ℝ) (u A : ℂ)
    {x : ℂ} (hx : x ≠ 0) :
    logarithmicDeriv (fun w ↦ A * mode d m p s u w) x =
      (-(p : ℂ)) * (A * mode d m p s u x) := by
  let D : ℝ := d.n * m
  let a := Complex.exp (-kappa * d.τ * (p : ℂ) ^ 2 / (2 * D))
  let b := rho D d.τ u (s + (p : ℝ) / D)
  have h := (((hasDerivAt_zpow (-p) x (Or.inl hx)).const_mul a).mul_const b).const_mul A
  change x * deriv (fun w ↦ A * (a * w ^ (-p) * b)) x = _
  rw [h.deriv]
  change x * (A * (a * (((-p : ℤ) : ℂ) * x ^ (-p - 1)) * b)) =
    (-(p : ℂ)) * (A * (a * x ^ (-p) * b))
  rw [Int.cast_neg, show x ^ (-p - 1) = x ^ (-p) * x⁻¹ by
    rw [sub_eq_add_neg, zpow_add₀ hx, zpow_neg_one]]
  field_simp [hx]

theorem iterate_logarithmicDeriv_mode (d : Data) (m : ℕ) (p : ℤ) (s : ℝ) (u : ℂ)
    (k : ℕ) {x : ℂ} (hx : x ≠ 0) :
    (logarithmicDeriv^[k]) (mode d m p s u) x = (-(p : ℂ)) ^ k * mode d m p s u x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hEq : (logarithmicDeriv^[k]) (mode d m p s u) =ᶠ[nhds x]
        (fun w ↦ (-(p : ℂ)) ^ k * mode d m p s u w) := by
      filter_upwards [continuousAt_id.eventually_ne hx] with w hw
      exact ih hw
    change x * deriv ((logarithmicDeriv^[k]) (mode d m p s u)) x = _
    rw [hEq.deriv_eq]
    change logarithmicDeriv (fun w ↦ (-(p : ℂ)) ^ k * mode d m p s u w) x = _
    rw [logarithmicDeriv_mode_mul _ _ _ _ _ _ hx, pow_succ']
    ring

/-- The modulus squared contribution in the mode remains negative in the summation index
throughout the lower half-plane. -/
theorem norm_mode {d : Data} {m : ℕ} (hm : 0 < m) (p : ℤ) (s : ℝ) (u : ℂ)
    {x : ℂ} (hx : x ≠ 0) :
    let D : ℝ := d.n * m
    ‖mode d m p s u x‖ =
      Real.sqrt (2 * D) * ‖Complex.sqrt (gaussianY d.τ u)‖ *
        Real.exp (Real.pi * u.im / D * (p : ℝ) ^ 2 -
          2 * Real.pi * (d.τ.im - u.im) * s * p -
          Real.pi * D * (d.τ.im - u.im) * s ^ 2 - p * Real.log ‖x‖) := by
  let D : ℝ := d.n * m
  have hD : 0 < D := mul_pos (by exact_mod_cast d.hn) (by exact_mod_cast hm)
  have hp : (p : ℂ) = ((p : ℝ) : ℂ) := by norm_cast
  have hz : ‖x ^ (-p)‖ = Real.exp (-(p : ℝ) * Real.log ‖x‖) := by
    rw [norm_zpow, ← Real.exp_log (zpow_pos (norm_pos_iff.mpr hx) _), Real.log_zpow]
    push_cast
    rfl
  have hq : (-kappa * d.τ * (p : ℂ) ^ 2 / (2 * (D : ℂ))).re =
      Real.pi * d.τ.im * (p : ℝ) ^ 2 / D := by
    rw [hp, ← Complex.ofReal_pow]
    simp [kappa, pow_two, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.normSq_apply]
    field_simp [hD.ne']
  have hg (z : ℝ) : ((Real.pi : ℂ) * Complex.I * D * (d.τ - u) * (z : ℂ) ^ 2).re =
      -Real.pi * D * (d.τ.im - u.im) * z ^ 2 := by
    rw [← Complex.ofReal_pow]
    simp [pow_two, Complex.mul_re, Complex.mul_im]
  change ‖Complex.exp (-kappa * d.τ * (p : ℂ) ^ 2 / (2 * (D : ℂ))) * x ^ (-p) *
      rho D d.τ u (s + (p : ℝ) / D)‖ = _
  simp only [rho, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hz, hq, hg]
  calc
    _ = Real.sqrt (2 * D) * ‖Complex.sqrt (gaussianY d.τ u)‖ *
        (Real.exp (Real.pi * d.τ.im * (p : ℝ) ^ 2 / D) *
          Real.exp (-(p : ℝ) * Real.log ‖x‖) *
          Real.exp (-Real.pi * D * (d.τ.im - u.im) * (s + (p : ℝ) / D) ^ 2)) := by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      change Real.pi * d.τ.im * (p : ℝ) ^ 2 / D + -(p : ℝ) * Real.log ‖x‖ +
          -Real.pi * D * (d.τ.im - u.im) * (s + (p : ℝ) / D) ^ 2 =
        Real.pi * u.im / D * (p : ℝ) ^ 2 - 2 * Real.pi * (d.τ.im - u.im) * s * p -
          Real.pi * D * (d.τ.im - u.im) * s ^ 2 - p * Real.log ‖x‖
      field_simp [hD.ne']
      ring

/-- A Gaussian in both integer tails dominates any fixed polynomial factor. -/
theorem summable_gaussian_polynomial {c : ℝ} (hc : 0 < c) (B : ℝ) (k : ℕ) :
    Summable (fun p : ℤ ↦ (1 + |(p : ℝ)|) ^ k *
      Real.exp (-c * (p : ℝ) ^ 2 + B * |(p : ℝ)|)) := by
  let A := (B + k + 1) ^ 2 / (4 * c)
  have hgeom : Summable (fun p : ℤ ↦ Real.exp (-|(p : ℝ)|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using Real.summable_exp_neg_nat
  refine (hgeom.mul_left (Real.exp A)).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
  let r : ℝ := |(p : ℝ)|
  have hr : 0 ≤ r := abs_nonneg _
  have hsq : (p : ℝ) ^ 2 = r ^ 2 := (sq_abs _).symm
  have hpoly : (1 + r) ^ k ≤ Real.exp (k * r) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp r]) k
  calc
    _ ≤ Real.exp (k * r) * Real.exp (-c * r ^ 2 + B * r) := by
      rw [hsq]
      exact mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      change (k : ℝ) * r + (-c * r ^ 2 + B * r) ≤ A + -r
      rw [← sub_le_iff_le_add]
      change (k : ℝ) * r + (-c * r ^ 2 + B * r) - -r ≤
        (B + k + 1) ^ 2 / (4 * c)
      rw [le_div_iff₀ (by positivity : 0 < 4 * c)]
      nlinarith [sq_nonneg (2 * c * r - (B + k + 1))]

/-- One bound works for every mode on a parameter region separated from the real axis,
including any fixed polynomial weight. -/
theorem mode_bound {d : Data} {m : ℕ} (hm : 0 < m) (p : ℤ) {s S : ℝ}
    {u x : ℂ} (hx : x ≠ 0) {ε B R K : ℝ} (hε : 0 < ε) (hu : u.im ≤ -ε)
    (hB : d.τ.im - u.im ≤ B) (hs : |s| ≤ S) (hxR : |Real.log ‖x‖| ≤ R)
    (hK : ‖Complex.sqrt (gaussianY d.τ u)‖ ≤ K) :
    let D : ℝ := d.n * m
    ‖mode d m p s u x‖ ≤ Real.sqrt (2 * D) * K *
      Real.exp (-(Real.pi * ε / D) * (p : ℝ) ^ 2 + (2 * Real.pi * B * S + R) * |(p : ℝ)|) := by
  let D : ℝ := d.n * m
  have hD : 0 < D := mul_pos (by exact_mod_cast d.hn) (by exact_mod_cast hm)
  have hTu : 0 ≤ d.τ.im - u.im := by linarith [d.hτ]
  have hBB := hTu.trans hB
  have hSS := (abs_nonneg s).trans hs
  have h2π : 0 ≤ 2 * Real.pi := by positivity
  have hquad : (Real.pi * u.im / D) * (p : ℝ) ^ 2 ≤
      -(Real.pi * ε / D) * (p : ℝ) ^ 2 := by
    rw [← neg_div, ← mul_neg]
    gcongr
  have hlin : -(2 * Real.pi * (d.τ.im - u.im) * s * (p : ℝ)) ≤
      (2 * Real.pi * B * S) * |(p : ℝ)| := calc
    _ ≤ |2 * Real.pi * (d.τ.im - u.im) * s * (p : ℝ)| := neg_le_abs _
    _ = (2 * Real.pi * (d.τ.im - u.im)) * |s| * |(p : ℝ)| := by
      simp only [abs_mul, abs_of_nonneg hTu, abs_of_nonneg h2π]
    _ ≤ _ := by gcongr
  have hlog : -(p : ℝ) * Real.log ‖x‖ ≤ R * |(p : ℝ)| := calc
    _ ≤ |-(p : ℝ) * Real.log ‖x‖| := le_abs_self _
    _ = |Real.log ‖x‖| * |(p : ℝ)| := by rw [abs_mul, abs_neg, mul_comm]
    _ ≤ _ := by gcongr
  have hconst : 0 ≤ Real.pi * D * (d.τ.im - u.im) * s ^ 2 := by positivity
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  rw [norm_mode hm p s u hx]
  gcongr
  linarith

/-- Absolute summability with any fixed polynomial weight over all integer modes. -/
theorem summable_modes {d : Data} {m : ℕ} (hm : 0 < m) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) (k : ℕ) :
    Summable (fun p : ℤ ↦ (1 + |(p : ℝ)|) ^ k * ‖mode d m p s u x‖) := by
  let D : ℝ := d.n * m
  have hD : 0 < D := mul_pos (by exact_mod_cast d.hn) (by exact_mod_cast hm)
  let C := Real.sqrt (2 * D) * ‖Complex.sqrt (gaussianY d.τ u)‖
  have hsum := (summable_gaussian_polynomial (div_pos (mul_pos Real.pi_pos (neg_pos.mpr hu)) hD)
    (2 * Real.pi * (d.τ.im - u.im) * |s| + |Real.log ‖x‖|) k).mul_left C
  refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
  rw [mul_left_comm]
  gcongr
  exact mode_bound hm p hx (neg_pos.mpr hu) (by simp) le_rfl le_rfl le_rfl le_rfl

/-- Separating the fixed mode at vertical parameter one leaves just a change of width
and an extra Gaussian. -/
theorem norm_mode_vertical {d : Data} {m : ℕ} (hm : 0 < m) (p : ℤ)
    (s : ℝ) (x : ℂ) {β : ℝ} (hβ : 1 ≤ β) :
    let D : ℝ := d.n * m
    ‖mode d m p s (verticalParameter d.τ β) x‖ =
      ‖mode d m p s (verticalParameter d.τ 1) x‖ *
        (Real.sqrt (D * (d.τ.im + β)) / Real.sqrt (D * (d.τ.im + 1))) *
        Real.exp (-Real.pi * D * (β - 1) * (s + (p : ℝ) / D) ^ 2) := by
  let D : ℝ := d.n * m
  have hD : 0 < D := mul_pos (by exact_mod_cast d.hn) (by exact_mod_cast hm)
  let z := s + (p : ℝ) / D
  let C := Complex.exp (-kappa * d.τ * (p : ℂ) ^ 2 / (2 * D)) * x ^ (-p)
  change ‖C * rho D d.τ (verticalParameter d.τ β) z‖ =
    ‖C * rho D d.τ (verticalParameter d.τ 1) z‖ *
      (Real.sqrt (D * (d.τ.im + β)) / Real.sqrt (D * (d.τ.im + 1))) *
      Real.exp (-Real.pi * D * (β - 1) * z ^ 2)
  have hy := d.hτ
  have hβ' := zero_le_one.trans hβ
  rw [rho_vertical hD.le (by positivity), rho_vertical hD.le (by positivity)]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, gaussianDensity,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]
  have hroot : Real.sqrt (D * (d.τ.im + 1)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show -Real.pi * (D * (d.τ.im + β)) * z ^ 2 =
    -Real.pi * (D * (d.τ.im + 1)) * z ^ 2 + -Real.pi * D * (β - 1) * z ^ 2 by ring, Real.exp_add]
  field_simp [hroot]

/-- On a region at distance at least `δ` from the center, the vertical modes decay at
a uniform exponential rate even with polynomial weights in the integer index. -/
theorem mode_offCenter {d : Data} {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (p : ℤ) (s : ℝ) (x : ℂ) (β : ℝ) (k : ℕ), 1 ≤ β →
        δ ≤ |s + (p : ℝ) / (d.n * m)| →
        (1 + |(p : ℝ)|) ^ k * ‖mode d m p s (verticalParameter d.τ β) x‖ ≤
          C * Real.exp (-c * (β - 1)) *
            ((1 + |(p : ℝ)|) ^ k * ‖mode d m p s (verticalParameter d.τ 1) x‖) := by
  let D : ℝ := d.n * m
  let c := Real.pi * D * δ ^ 2 / 2
  let A := d.τ.im + 1
  have hA : 0 < A := add_pos d.hτ zero_lt_one
  have hD : 0 < D := mul_pos (by exact_mod_cast d.hn) (by exact_mod_cast hm)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨Real.exp (c * A) / Real.sqrt (c * A), c, by positivity, hc, ?_⟩
  intro p s x β k hβ hdist
  let z := s + (p : ℝ) / D
  have hβ' : 0 ≤ β - 1 := sub_nonneg.mpr hβ
  have hwidth : 0 < d.τ.im + β := add_pos_of_pos_of_nonneg d.hτ (zero_le_one.trans hβ)
  have hsq : δ ^ 2 ≤ z ^ 2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ hδ.le hdist 2
  have hGaussian : Real.exp (-Real.pi * D * (β - 1) * z ^ 2) ≤ Real.exp (-(2 * c) * (β - 1)) := by
    rw [Real.exp_le_exp]
    have := mul_nonneg (mul_nonneg (mul_pos Real.pi_pos hD).le hβ') (sub_nonneg.mpr hsq)
    dsimp [c]
    nlinarith
  have hsqrt (t : ℝ) (ht : 0 ≤ t) : Real.sqrt t ≤ Real.exp t := by
    have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
    have hs1 : Real.sqrt t ≤ t + 1 := by nlinarith [sq_nonneg (Real.sqrt t - 1)]
    linarith [Real.add_one_le_exp t]
  have hwidthRatio : Real.sqrt (D * (d.τ.im + β)) / Real.sqrt (D * A) ≤
      (Real.exp (c * A) / Real.sqrt (c * A)) * Real.exp (c * (β - 1)) := by
    have hratio : Real.sqrt (D * (d.τ.im + β)) / Real.sqrt (D * A) =
        Real.sqrt (c * (d.τ.im + β)) / Real.sqrt (c * A) := by
      rw [Real.sqrt_mul hD.le, Real.sqrt_mul hD.le, Real.sqrt_mul hc.le, Real.sqrt_mul hc.le]
      have hA' := Real.sqrt_pos.mpr hA
      have hD' := Real.sqrt_pos.mpr hD
      have hc' := Real.sqrt_pos.mpr hc
      field_simp
    rw [hratio]
    conv_rhs => rw [div_mul_eq_mul_div, ← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [show c * A + c * (β - 1) = c * (d.τ.im + β) by dsimp [A]; ring]
    exact hsqrt _ (mul_nonneg hc.le hwidth.le)
  rw [norm_mode_vertical hm p s x hβ]
  change _ ≤ (Real.exp (c * A) / Real.sqrt (c * A)) * Real.exp (-c * (β - 1)) * _
  calc
    _ ≤ (1 + |(p : ℝ)|) ^ k * (‖mode d m p s (verticalParameter d.τ 1) x‖ *
        ((Real.exp (c * A) / Real.sqrt (c * A)) * Real.exp (c * (β - 1))) *
        Real.exp (-(2 * c) * (β - 1))) := by gcongr
    _ = _ := by
      rw [show -c * (β - 1) = c * (β - 1) + -(2 * c) * (β - 1) by ring, Real.exp_add]
      ring

end FormalNeighborhoods
