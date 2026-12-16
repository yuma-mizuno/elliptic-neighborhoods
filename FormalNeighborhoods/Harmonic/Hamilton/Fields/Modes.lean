module

public import FormalNeighborhoods.Harmonic.Analysis.Mode.Series
public import FormalNeighborhoods.Completion.Solution
public import FormalNeighborhoods.Harmonic.Theta.Dual

/-! Gaussian mode products and the real-center fields, with their theta and deck laws. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open Complex Filter PowerSeries Set
open scoped ComplexConjugate

variable {d : Data}

/-- The Gaussian exponent of a single mode without its elliptic monomial. -/
def modeExponent (d : Data) (m : ℕ) (p : ℤ) (s : ℝ) (u : ℂ) : ℂ :=
  let D : ℂ := d.n * m
  (-kappa * d.τ * (p : ℂ) ^ 2 / (2 * D)) +
    kappa / 2 * D * (d.τ - u) * ((s : ℂ) + (p : ℂ) / D) ^ 2

/-- Express a mode using its Gaussian exponent and elliptic monomial. -/
theorem mode_eq_exp (d : Data) (m : ℕ) (p : ℤ) (s : ℝ) (u x : ℂ) :
    mode d m p s u x = (Real.sqrt (2 * d.n * m) : ℂ) *
      Complex.sqrt (gaussianY d.τ u) * Complex.exp (modeExponent d m p s u) * x ^ (-p) := by
  simp only [mode, rho, modeExponent, Complex.exp_add]
  push_cast
  have hr : Real.sqrt (2 * ((d.n : ℝ) * m)) = Real.sqrt (2 * d.n * m) := by
    rw [mul_assoc]
  rw [hr]
  have he : kappa / 2 * (d.n * (m : ℂ)) = (Real.pi : ℂ) * I * (d.n * (m : ℂ)) := by
    unfold kappa
    ring
  rw [he]
  ring

/-- The excess in the quadratic Fourier exponent when modes of heights `a` and `b`
are combined. -/
def modeProductGap (n a b : ℕ) (p r : ℤ) : ℂ :=
  ((b : ℂ) * p - (a : ℂ) * r) ^ 2 / (2 * n * a * b * ((a : ℂ) + b))

private theorem modeExponent_add (d : Data) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (p r : ℤ) (s : ℝ) (u : ℂ) :
    modeExponent d a p s u + modeExponent d b r s u =
      -kappa * u * modeProductGap d.n a b p r + modeExponent d (a + b) (p + r) s u := by
  have hn : (d.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.hn.ne'
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hab : (a : ℂ) + b ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  unfold modeExponent modeProductGap
  push_cast
  field_simp [hn, ha', hb', hab]
  ring

private theorem product_normalization {n a b : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (2 * n * a) * Real.sqrt (2 * n * b) =
      Real.sqrt (2 * n * a * b / ((a : ℝ) + b)) * Real.sqrt (2 * n * ((a : ℝ) + b)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hab := (add_pos ha' hb').ne'
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp [hab]

/-- Products of two Gaussian Fourier modes at the same parameters combine into a single
mode with height and Fourier index both added. -/
theorem mode_product (d : Data) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (p r : ℤ) (s : ℝ) (u : ℂ) {x : ℂ} (hx : x ≠ 0) :
    mode d a p s u x * mode d b r s u x =
      ((Real.sqrt (2 * d.n * a * b / ((a : ℝ) + b)) : ℂ) *
        Complex.sqrt (gaussianY d.τ u) * Complex.exp (-kappa * u * modeProductGap d.n a b p r)) *
          mode d (a + b) (p + r) s u x := by
  simp only [mode_eq_exp, Nat.cast_add]
  let A := (Real.sqrt (2 * d.n * a) : ℂ)
  let B := (Real.sqrt (2 * d.n * b) : ℂ)
  let Y := Complex.sqrt (gaussianY d.τ u)
  let ea := modeExponent d a p s u
  let eb := modeExponent d b r s u
  let e := modeExponent d (a + b) (p + r) s u
  let C := (Real.sqrt (2 * d.n * a * b / ((a : ℝ) + b)) : ℂ)
  let Z := (Real.sqrt (2 * d.n * ((a : ℝ) + b)) : ℂ)
  change A * Y * Complex.exp ea * x ^ (-p) * (B * Y * Complex.exp eb * x ^ (-r)) =
    C * Y * Complex.exp (-kappa * u * modeProductGap d.n a b p r) * (Z * Y * Complex.exp e * x ^ (-(p + r)))
  have hroot : A * B = C * Z := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, product_normalization d.hn ha hb]
  calc
    _ = (A * B) * Y ^ 2 * (Complex.exp ea * Complex.exp eb) * (x ^ (-p) * x ^ (-r)) := by ring
    _ = _ := by
      rw [hroot, ← Complex.exp_add, modeExponent_add d ha hb, Complex.exp_add, ← zpow_add₀ hx,
        ← neg_add]
      ring

private theorem sub_conj_eq (z : ℂ) : z - conj z = 2 * (z.im : ℂ) * I := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, two_mul, sub_eq_add_neg]

private theorem gaussianY_conj (τ : ℂ) : gaussianY τ (conj τ) = τ.im := by
  rw [gaussianY, sub_conj_eq τ]
  field_simp [I_ne_zero]

private theorem mode_at_conj_term (d : Data) {m : ℕ} (hm : 0 < m) (p : ℤ) (z : ℂ) :
    mode d m p (d.s z) (conj d.τ) (Complex.exp (kappa * z)) =
      (Real.sqrt (2 * d.n * m * d.τ.im) : ℂ) * (frame d m z *
        conj (frame d m z * Complex.exp (kappa * (d.τ * (p : ℂ) ^ 2 / (2 * d.n * m) + p * z)))) := by
  have hn : (d.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.hn.ne'
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hy : (d.τ.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr d.hτ.ne'
  have hs : (d.s z : ℂ) * (d.τ - conj d.τ) = z - conj z := by
    rw [sub_conj_eq d.τ, sub_conj_eq z, Data.s, ofReal_div]
    field_simp [hy]
  have hκ : conj kappa = -kappa := by
    simp only [kappa, map_mul, map_ofNat, conj_ofReal, conj_I, mul_neg]
  rw [mode_eq_exp, gaussianY_conj, sqrt_of_nonneg (by exact_mod_cast d.hτ.le)]
  simp only [ofReal_re]
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), mul_assoc,
    ← Complex.exp_intCast_mul, ← Complex.exp_add]
  unfold frame
  rw [← Complex.exp_add, ← Complex.exp_conj, ← Complex.exp_add]
  suffices he :
      modeExponent d m p (d.s z) (conj d.τ) + ((-p : ℤ) : ℂ) * (kappa * z) =
        kappa / 2 * d.n * m * d.τ * (d.s z : ℂ) ^ 2 +
          conj (kappa / 2 * d.n * m * d.τ * (d.s z : ℂ) ^ 2 +
            kappa * (d.τ * (p : ℂ) ^ 2 / (2 * d.n * m) + p * z)) by rw [he]
  simp only [modeExponent, Int.cast_neg, map_add, map_mul, map_pow, map_div₀,
    map_natCast, map_intCast, map_ofNat, conj_ofReal, hκ]
  field_simp [hn, hm']
  linear_combination (2 * (d.n : ℂ) * m * kappa * p) * hs

/-- Sum of modes whose integer indices have the fixed residue `j`. -/
def modeSum (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ) (u x : ℂ) : ℂ :=
  ∑' p : ℤ, if p % (↑(d.n * m) : ℤ) = j.val then mode d m p s u x else 0

/-- The Gaussian modes on the conjugate-period slice are the dual theta modes in the
holomorphic frame. -/
theorem mode_at_conj (d : Data) (m : ℕ) (j : Fin (d.n * m)) (z : ℂ) :
    modeSum d m j (d.s z) (conj d.τ) (Complex.exp (kappa * z)) = frame d m z * eta d m j z := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun he ↦ by
    simp [he] at j
    exact Fin.elim0 j
  have hsum := ((Complex.hasSum_conj'.mpr ((sigma_hasSum d m j z).mul_left (frame d m z))).mul_left
    (Real.sqrt (2 * d.n * m * d.τ.im) : ℂ)).mul_left (frame d m z)
  unfold modeSum eta
  rw [← hsum.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  unfold thetaTerm
  split_ifs
  · rw [mode_at_conj_term d hm]
    ring
  · simp

/-- Gaussian Hamiltonian potential, with one Fourier sum for each nonzero height. -/
def fieldA (d : Data) (ξ : Walls d) (s : ℝ) (u x : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m ↦ -kappa⁻¹ * ∑ j : Fin (d.n * m), ξ m j * modeSum d m j s u x

theorem potential_at_conj (d : Data) (ξ : Walls d) (z : ℂ) (m : ℕ) :
    coeff m (fieldA d ξ (d.s z) (conj d.τ) (Complex.exp (kappa * z))) =
      coeff m (thetaPotential ξ) z := by
  simp only [fieldA, thetaPotential, coeff_mk, mode_at_conj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Mode of the second Hamiltonian field, obtained by multiplying by the signed displacement
and dividing by twice the period difference. -/
def modeFlux (d : Data) (m : ℕ) (p : ℤ) (s : ℝ) (u x : ℂ) : ℂ :=
  -((s : ℂ) + (p : ℂ) / (d.n * m)) * mode d m p s u x / (2 * (d.τ - u))

theorem mode_hasDerivAt_s (d : Data) (m : ℕ) (p : ℤ) (s : ℝ) (u x : ℂ) :
    HasDerivAt (fun t : ℝ ↦ mode d m p t u x)
      ((kappa * (d.n * m) * (d.τ - u) * ((s : ℂ) + (p : ℂ) / (d.n * m))) *
        mode d m p s u x) s := by
  let D : ℝ := d.n * m
  let c : ℝ := (p : ℝ) / D
  let C := Complex.exp (-kappa * d.τ * (p : ℂ) ^ 2 / (2 * D)) * x ^ (-p)
  have hr := ((rho_deriv_s D d.τ u (s + c)).scomp s ((hasDerivAt_id s).add_const c)).const_mul C
  change HasDerivAt (fun t : ℝ ↦ C * rho D d.τ u (t + c)) _ s
  refine hr.congr_deriv ?_
  simp only [one_smul, mode]
  change C * (kappa * (D : ℂ) * (d.τ - u) * ((s + c : ℝ) : ℂ) * rho D d.τ u (s + c)) =
    kappa * (d.n * m) * (d.τ - u) * ((s : ℂ) + (p : ℂ) / (d.n * m)) *
      (C * rho D d.τ u (s + c))
  simp only [D, c]
  push_cast
  ring

theorem modeFlux_hasDerivAt_s (d : Data) (m : ℕ) (p : ℤ) (s : ℝ) (u x : ℂ) :
    HasDerivAt (fun t : ℝ ↦ modeFlux d m p t u x)
      (-(mode d m p s u x +
        ((s : ℂ) + (p : ℂ) / (d.n * m)) *
          (kappa * (d.n * m) * (d.τ - u) * ((s : ℂ) + (p : ℂ) / (d.n * m))) *
            mode d m p s u x) / (2 * (d.τ - u))) s := by
  have hcast : HasDerivAt ((↑) : ℝ → ℂ) 1 s := (hasDerivAt_id (s : ℂ)).comp_ofReal
  have hz := (hcast.add_const ((p : ℂ) / (d.n * m))).neg
  refine ((hz.mul (mode_hasDerivAt_s d m p s u x)).div_const (2 * (d.τ - u))).congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- The heat-equation identity for the Gaussian coefficient, with the multiplicative
coordinate held fixed during the displacement derivative. -/
theorem mode_hasDerivAt_u (d : Data) (m : ℕ) (p : ℤ) (s : ℝ) {u : ℂ} (hu : u.im < 0) (x : ℂ) :
    HasDerivAt (fun v : ℂ ↦ mode d m p s v x) (deriv (fun t : ℝ ↦ modeFlux d m p t u x) s) u := by
  let D : ℝ := d.n * m
  let c : ℝ := (p : ℝ) / D
  let C := Complex.exp (-kappa * d.τ * (p : ℂ) ^ 2 / (2 * D)) * x ^ (-p)
  let F : ℝ → ℂ := fun z ↦ -(z : ℂ) * rho D d.τ u z / (2 * (d.τ - u))
  have hF : DifferentiableAt ℝ F (s + c) := by
    have hcast : HasDerivAt ((↑) : ℝ → ℂ) 1 (s + c) :=
      (hasDerivAt_id ((s + c : ℝ) : ℂ)).comp_ofReal
    exact ((hcast.neg.mul (rho_deriv_s D d.τ u (s + c))).div_const _).differentiableAt
  have hf := ((hF.hasDerivAt.scomp s ((hasDerivAt_id s).add_const c)).const_mul C).deriv
  change deriv (fun t : ℝ ↦ C * F (t + c)) s = _ at hf
  have he : (fun t : ℝ ↦ modeFlux d m p t u x) = fun t : ℝ ↦ C * F (t + c) := by
    funext t
    simp only [modeFlux, F, C, mode, c, D]
    push_cast
    ring
  rw [he, hf, one_smul]
  exact (rho_deriv D (hu.trans d.hτ) (s + c)).const_mul C

private theorem period_sub_ne_zero (d : Data) {u : ℂ} (hu : u.im < 0) : d.τ - u ≠ 0 := by
  intro he
  have him := congrArg Complex.im (sub_eq_zero.mp he)
  linarith [d.hτ]

/-- The two horizontal equations on a single Gaussian mode. -/
theorem mode_horizontal_equations (d : Data) {m : ℕ} (hm : 0 < m) (p : ℤ) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    (kappa * logarithmicDeriv (fun w ↦ mode d m p s u w) x +
        (d.τ - u)⁻¹ * deriv (fun t : ℝ ↦ mode d m p t u x) s =
      kappa * (d.n * m) * s * mode d m p s u x) ∧
    (kappa * logarithmicDeriv (fun w ↦ modeFlux d m p s u w) x +
        (d.τ - u)⁻¹ * deriv (fun t : ℝ ↦ modeFlux d m p t u x) s =
      kappa * (d.n * m) * s * modeFlux d m p s u x -
        mode d m p s u x / (2 * (d.τ - u) ^ 2)) := by
  have hT := period_sub_ne_zero d hu
  have hn : (d.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.hn.ne'
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hxmode := logarithmicDeriv_mode_mul d m p s u 1 hx
  simp only [one_mul] at hxmode
  constructor
  · rw [hxmode, (mode_hasDerivAt_s d m p s u x).deriv]
    field_simp [hT, hn, hm']
    ring
  · have he : (fun w ↦ modeFlux d m p s u w) =
        fun w ↦ (-((s : ℂ) + (p : ℂ) / (d.n * m)) / (2 * (d.τ - u))) * mode d m p s u w := by
      funext w
      unfold modeFlux
      ring
    rw [he, logarithmicDeriv_mode_mul d m p s u _ hx, (modeFlux_hasDerivAt_s d m p s u x).deriv]
    unfold modeFlux
    field_simp [hT, hn, hm']
    ring

/-- The deck multiplier in the independent multiplicative variable. -/
def fieldFactor (d : Data) (m : ℕ) (x : ℂ) : ℂ :=
  Complex.exp (-kappa * d.τ * (d.n * m) / 2) * x ^ (-(↑(d.n * m) : ℤ))

private theorem mode_center_shift (d : Data) {m : ℕ} (hm : 0 < m) (p : ℤ) (s : ℝ) :
    (s : ℂ) + 1 + (p : ℂ) / (d.n * m) =
      (s : ℂ) + ((p + ↑(d.n * m) : ℤ) : ℂ) / (d.n * m) := by
  have hn : (d.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.hn.ne'
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  push_cast
  field_simp [hn, hm']
  ring

/-- The deck operation shifts the integer index by the degree of the mode. -/
theorem mode_deck (d : Data) {m : ℕ} (hm : 0 < m) (p : ℤ) (s : ℝ) (u : ℂ)
    {x : ℂ} (hx : x ≠ 0) :
    fieldFactor d m x * mode d m p (s + 1) u (Complex.exp (kappa * d.τ) * x) =
      mode d m (p + ↑(d.n * m)) s u x := by
  have hn : (d.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.hn.ne'
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [fieldFactor, mode_eq_exp, mul_zpow, ← Complex.exp_intCast_mul]
  let D : ℂ := d.n * m
  let l : ℤ := d.n * m
  let A := (Real.sqrt (2 * d.n * m) : ℂ) * Complex.sqrt (gaussianY d.τ u)
  let E := -kappa * d.τ * D / 2
  let F := modeExponent d m p (s + 1) u
  let K := ((-p : ℤ) : ℂ) * (kappa * d.τ)
  change Complex.exp E * x ^ (-l) * (A * Complex.exp F * (Complex.exp K * x ^ (-p))) =
    A * Complex.exp (modeExponent d m (p + l) s u) * x ^ (-(p + l))
  calc
    _ = A * (Complex.exp (E + F + K) * (x ^ (-p) * x ^ (-l))) := by
      simp only [Complex.exp_add]
      ring
    _ = _ := by
      rw [← zpow_add₀ hx, ← neg_add]
      suffices he : E + F + K = modeExponent d m (p + l) s u by rw [he]; ring
      simp only [E, F, K, modeExponent, D, l, ofReal_add, ofReal_one, mode_center_shift d hm]
      push_cast
      field_simp [hn, hm']
      ring

theorem modeFlux_deck (d : Data) {m : ℕ} (hm : 0 < m) (p : ℤ) (s : ℝ) (u : ℂ)
    {x : ℂ} (hx : x ≠ 0) :
    fieldFactor d m x * modeFlux d m p (s + 1) u (Complex.exp (kappa * d.τ) * x) =
      modeFlux d m (p + ↑(d.n * m)) s u x := by
  unfold modeFlux
  rw [Complex.ofReal_add, Complex.ofReal_one, mode_center_shift d hm,
    ← mode_deck d hm p s u hx]
  ring

private theorem residue_mode_deck (d : Data) (m : ℕ) (j : Fin (d.n * m))
    (f g : ℤ → ℂ) (c : ℂ) (h : ∀ p, c * f p = g (p + ↑(d.n * m))) :
    c * (∑' p : ℤ, if p % (↑(d.n * m) : ℤ) = j.val then f p else 0) =
      ∑' p : ℤ, if p % (↑(d.n * m) : ℤ) = j.val then g p else 0 := by
  rw [← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight (↑(d.n * m) : ℤ)).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [Equiv.coe_addRight, Int.add_emod_right]
  split_ifs
  · exact h p
  · simp

/-- The flux accompanying the Gaussian Hamiltonian potential. -/
def fieldU (d : Data) (ξ : Walls d) (s : ℝ) (u x : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m ↦ -kappa⁻¹ * ∑ j : Fin (d.n * m), ξ m j *
    (∑' p : ℤ, if p % (↑(d.n * m) : ℤ) = j.val then modeFlux d m p s u x else 0)

theorem fields_deck (d : Data) (ξ : Walls d) (m : ℕ) (s : ℝ) (u : ℂ)
    {x : ℂ} (hx : x ≠ 0) :
    (fieldFactor d m x * coeff m (fieldA d ξ (s + 1) u (Complex.exp (kappa * d.τ) * x)) =
      coeff m (fieldA d ξ s u x)) ∧
    (fieldFactor d m x * coeff m (fieldU d ξ (s + 1) u (Complex.exp (kappa * d.τ) * x)) =
      coeff m (fieldU d ξ s u x)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [fieldA, fieldU]
  constructor
  · simp only [fieldA, coeff_mk, modeSum]
    rw [← mul_assoc, mul_comm (fieldFactor d m x), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm (fieldFactor d m x),
      residue_mode_deck d m j _ (fun p ↦ mode d m p s u x) _ (fun p ↦ mode_deck d hm p s u hx)]
  · simp only [fieldU, coeff_mk]
    rw [← mul_assoc, mul_comm (fieldFactor d m x), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm (fieldFactor d m x),
      residue_mode_deck d m j _ (fun p ↦ modeFlux d m p s u x) _
        (fun p ↦ modeFlux_deck d hm p s u hx)]

/-- Reindexing a matrix coefficient by a full period shifts the summation index
by the corresponding period in the first factor. -/
theorem matrix_periodic (d : Data) (u : ℂ) (a b : ℕ)
    (i : Fin (d.n * a)) (j : Fin (d.n * b)) (k p t : ℤ) :
    starTerm d u a b i j (k + t * (↑(d.n * (a + b)) : ℤ)) (p + t * (↑(d.n * a) : ℤ)) =
      starTerm d u a b i j k p := by
  have hr : k + t * (↑(d.n * (a + b)) : ℤ) - (p + t * (↑(d.n * a) : ℤ)) =
      k - p + t * (↑(d.n * b) : ℤ) := by
    push_cast
    ring
  unfold starTerm
  simp only [hr, Int.add_mul_emod_self_right]
  split_ifs
  · congr 1
    push_cast
    ring
  · rfl

private def residueIndex (D : ℕ) (hD : 0 < D) (p : ℤ) : Fin D :=
  ⟨(p % (D : ℤ)).toNat, by
    have hD' : (0 : ℤ) < D := by exact_mod_cast hD
    have hlt : p % (D : ℤ) < D := Int.emod_lt_of_pos _ hD'
    have he := Int.toNat_of_nonneg (Int.emod_nonneg p hD'.ne')
    exact_mod_cast (show ((p % (D : ℤ)).toNat : ℤ) < D by rwa [he])⟩

private theorem residueIndex_val (D : ℕ) (hD : 0 < D) (p : ℤ) :
    ((residueIndex D hD p).val : ℤ) = p % (D : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg p (by exact_mod_cast hD.ne'))

private theorem hasSum_starTerm_int (d : Data) {u : ℂ} (hu : u.im < 0) (a b : ℕ)
    (i : Fin (d.n * a)) (j : Fin (d.n * b)) (hD : 0 < d.n * (a + b)) (k : ℤ) :
    let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
    HasSum (starTerm d u a b i j k) (conj (productCoeff e a b i j (residueIndex _ hD k))) := by
  let D := d.n * (a + b)
  let K := residueIndex D hD k
  let t := k / (D : ℤ)
  have hk : (K.val : ℤ) + t * (D : ℤ) = k := by
    rw [residueIndex_val, Int.emod_add_ediv_mul]
  apply (Equiv.addRight (t * (↑(d.n * a) : ℤ))).hasSum_iff.mp
  have h := productFormula d u hu a b i j K
  refine h.congr_fun fun p ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_addRight]
  rw [← hk, matrix_periodic]

/-- A Gaussian mode restricted to the specified theta residue class. -/
def residueMode (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ) (u x : ℂ) (p : ℤ) :
    ℂ := if p % (↑(d.n * m) : ℤ) = j.val then mode d m p s u x else 0

/-- The norms of the modes in a theta residue class are summable on the lower half-plane. -/
theorem summable_norm_residueMode (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    Summable fun p ↦ ‖residueMode d m j s u x p‖ := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun he ↦ by
    simp [he] at j
    exact Fin.elim0 j
  have hs : Summable fun p ↦ ‖mode d m p s u x‖ := by
    simpa using summable_modes hm s hu hx 0
  refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  unfold residueMode
  split_ifs <;> simp

/-- The product of residue-class mode sums has the conjugated theta product matrix
as its coefficients. -/
theorem modeSum_product (d : Data) (a b : ℕ) (i : Fin (d.n * a)) (j : Fin (d.n * b))
    (s : ℝ) {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
    modeSum d a i s u x * modeSum d b j s u x =
      ((Real.sqrt (2 * d.n * a * b / ((a : ℝ) + b)) : ℂ) * Complex.sqrt (gaussianY d.τ u)) *
        ∑ k : Fin (d.n * (a + b)), conj (productCoeff e a b i j k) *
          modeSum d (a + b) k s u x := by
  classical
  let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
  let A := residueMode d a i s u x
  let B := residueMode d b j s u x
  let C := (Real.sqrt (2 * d.n * a * b / ((a : ℝ) + b)) : ℂ) * Complex.sqrt (gaussianY d.τ u)
  have ha : 0 < a := Nat.pos_of_ne_zero fun he ↦ by simp [he] at i; exact Fin.elim0 i
  have hb : 0 < b := Nat.pos_of_ne_zero fun he ↦ by simp [he] at j; exact Fin.elim0 j
  let D := d.n * (a + b)
  have hD : 0 < D := Nat.mul_pos d.hn (Nat.add_pos_left ha b)
  let K := residueIndex D hD
  let M := fun (k : Fin D) ↦ conj (productCoeff e a b i j k)
  have hA := summable_norm_residueMode d a i s hu hx
  have hB := summable_norm_residueMode d b j s hu hx
  have H := (summable_norm_iff.mp hA).hasSum.mul (summable_norm_iff.mp hB).hasSum
    (summable_mul_of_summable_norm hA hB)
  let E : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    ⟨fun kp ↦ (kp.2, kp.1 - kp.2), fun pq ↦ (pq.1 + pq.2, pq.1),
      by intro kp; simp, by intro pq; simp⟩
  have H' := E.hasSum_iff.mpr H
  have hrow (k : ℤ) : HasSum (fun p : ℤ ↦ A p * B (k - p))
      (C * (M (K k) * mode d (a + b) k s u x)) := by
    refine (((hasSum_starTerm_int d hu a b i j hD k).mul_right
      (mode d (a + b) k s u x)).mul_left C).congr_fun fun p ↦ ?_
    by_cases h : p % (↑(d.n * a) : ℤ) = i.val ∧ (k - p) % (↑(d.n * b) : ℤ) = j.val
    · simp only [A, B, residueMode, starTerm, h.1, h.2, and_self, ↓reduceIte]
      rw [mode_product d ha hb p (k - p) s u hx, show p + (k - p) = k by omega]
      unfold C modeProductGap
      push_cast
      rw [show (b : ℂ) * p - (a : ℂ) * ((k : ℂ) - p) =
        ((a : ℂ) + b) * p - a * (k : ℂ) by ring]
      ring_nf
    · by_cases hi : p % (↑(d.n * a) : ℤ) = i.val
      · have hj : ¬ (k - p) % (↑(d.n * b) : ℤ) = j.val := fun hj ↦ h ⟨hi, hj⟩
        simp only [A, B, residueMode, starTerm, hi, hj, and_false, ↓reduceIte, mul_zero, zero_mul]
      · simp only [A, B, residueMode, starTerm, hi, false_and, ↓reduceIte, mul_zero, zero_mul]
  have H'' := H'.prod_fiberwise hrow
  have hg (k : ℤ) : M (K k) * mode d (a + b) k s u x =
      ∑ j' : Fin D, M j' * residueMode d (a + b) j' s u x k := by
    rw [Finset.sum_eq_single (K k)]
    · simp only [residueMode, K, residueIndex_val, D, ↓reduceIte]
    · intro j' _ hne
      have hne' : k % (D : ℤ) ≠ (j'.val : ℤ) := by
        intro he
        apply hne
        apply Fin.ext
        exact_mod_cast (he.symm.trans (residueIndex_val D hD k).symm)
      simp only [residueMode, D] at hne' ⊢
      simp only [hne', ↓reduceIte, mul_zero]
    · simp
  change ((∑' p : ℤ, A p) * ∑' q : ℤ, B q) =
    C * ∑ k : Fin D, M k * modeSum d (a + b) k s u x
  rw [← H''.tsum_eq, tsum_mul_left]
  simp only [hg]
  congr 1
  rw [Summable.tsum_finsetSum]
  · simp only [tsum_mul_left, modeSum, residueMode]
  · intro j' _
    exact ((summable_norm_iff.mp (summable_norm_residueMode d (a + b) j' s hu hx)).mul_left (M j'))

private theorem anomaly_mode_normalization (d : Data) {u : ℂ} (hu : u.im < 0)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let m : ℝ := (a : ℝ) + b
    let Y := halfPeriod d u
    let R := rootPeriod d u
    (-kappa⁻¹) * ((Real.sqrt (2 * d.n) : ℂ) / (32 * Real.pi * I * Y * R)) *
        (Real.sqrt (m * a * b) : ℂ) =
      (m : ℂ) / (4 * (d.τ - u) ^ 2) * (-kappa⁻¹) ^ 2 *
        ((Real.sqrt (2 * d.n * a * b / m) : ℂ) * R) := by
  let m : ℝ := (a : ℝ) + b
  let P := (Real.sqrt (2 * d.n * a * b / m) : ℂ)
  let Y := halfPeriod d u
  let R := rootPeriod d u
  let T := d.τ - u
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hm : 0 < m := add_pos ha' hb'
  have hroot :
      Real.sqrt (2 * d.n) * Real.sqrt (m * a * b) =
        m * Real.sqrt (2 * d.n * a * b / m) := by
    nth_rw 2 [← Real.sqrt_sq hm.le]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hm.ne']
  have hroot' := congrArg Complex.ofReal hroot
  simp only [ofReal_mul] at hroot'
  have hT : T = 2 * I * Y := by
    simp [T, Y, halfPeriod, mul_div_cancel₀ _ (show (2 : ℂ) * I ≠ 0 by simp [I_ne_zero])]
  have hR : R ^ 2 = Y := rootPeriod_sq d hu
  have hY : Y ≠ 0 := halfPeriod_ne_zero d hu
  have hR' : R ≠ 0 := fun h ↦ hY (by simpa [h] using hR.symm)
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hi := I_ne_zero
  change -kappa⁻¹ * ((Real.sqrt (2 * d.n) : ℂ) / (32 * Real.pi * I * Y * R)) *
      (Real.sqrt (m * a * b) : ℂ) = (m : ℂ) / (4 * T ^ 2) * (-kappa⁻¹) ^ 2 * (P * R)
  calc
    _ = -kappa⁻¹ * ((m : ℂ) * P) / (32 * Real.pi * I * Y * R) := by
      rw [← hroot']
      ring
    _ = _ := by
      rw [hT, kappa]
      field_simp [hY, hR', hπ, hi]
      linear_combination -32 * P * (hR + Y * I_sq)

private theorem weighted_mode_product (d : Data) (a b : ℕ) (ξ : Walls d) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
    (∑ i, ξ a i * modeSum d a i s u x) * (∑ j, ξ b j * modeSum d b j s u x) =
      ∑ k : Fin (d.n * (a + b)),
        ((Real.sqrt (2 * d.n * a * b / ((a : ℝ) + b)) : ℂ) * Complex.sqrt (gaussianY d.τ u)) *
          (∑ i, ∑ j, conj (productCoeff e a b i j k) * ξ a i * ξ b j) *
          modeSum d (a + b) k s u x := by
  let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
  let C := (Real.sqrt (2 * d.n * a * b / ((a : ℝ) + b)) : ℂ) * Complex.sqrt (gaussianY d.τ u)
  let F (i : Fin (d.n * a)) (j : Fin (d.n * b)) (k : Fin (d.n * (a + b))) :=
    C * (conj (productCoeff e a b i j k) * ξ a i * ξ b j) * modeSum d (a + b) k s u x
  dsimp only
  calc
    _ = ∑ i, ∑ j, ∑ k, F i j k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc
        _ = ξ a i * ξ b j * (modeSum d a i s u x * modeSum d b j s u x) := by ring
        _ = _ := by
          rw [modeSum_product d a b i j s hu hx]
          simp only [mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          unfold F C e
          ring_nf
    _ = ∑ i, ∑ k, ∑ j, F i j k := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, F i j k := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [F, C, e, Finset.mul_sum, Finset.sum_mul]

/-- In the coefficient of each height, the anomaly source equals the quadratic term
of the Gaussian Hamiltonian equation. -/
theorem field_anomaly_quadratic (d : Data) (ξ : Walls d) (s : ℝ) (m : ℕ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    -kappa⁻¹ * (∑ k : Fin (d.n * m), anomaly d u ξ m k * modeSum d m k s u x) =
      coeff m (fieldA d ξ s u x * euler (fieldA d ξ s u x)) / (2 * (d.τ - u) ^ 2) := by
  let A := fieldA d ξ s u x
  let Y := halfPeriod d u
  let R := rootPeriod d u
  let E := (Real.sqrt (2 * d.n) : ℂ) / (32 * Real.pi * I * Y * R)
  let L := (m : ℂ) / (4 * (d.τ - u) ^ 2)
  let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
  have hsquare : L * coeff m (A * A) = coeff m (A * euler A) / (2 * (d.τ - u) ^ 2) := by
    have h := twice_coeff_mul_euler A m
    change (m : ℂ) / (4 * (d.τ - u) ^ 2) * coeff m (A * A) = _
    field_simp [period_sub_ne_zero d hu]
    linear_combination -2 * h
  rw [← hsquare, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  have hzero : coeff 0 A = 0 := by simp [A, fieldA]
  rw [Nat.sub_self, hzero, mul_zero, add_zero, ← Fin.sum_univ_eq_sum_range]
  have hR : Complex.sqrt (gaussianY d.τ u) = R := sqrt_eq_exp (halfPeriod_ne_zero d hu)
  let S (a : Fin m) (k : Fin (d.n * m)) : ℂ :=
    let b := m - a.val
    let r : Fin (d.n * (a.val + b)) := k.cast (by rw [Nat.add_sub_of_le a.isLt.le])
    (Real.sqrt ((m : ℝ) * a.val * b) : ℂ) *
      ∑ i : Fin (d.n * a.val), ∑ j : Fin (d.n * b),
        conj (productCoeff e a.val b i j r) * ξ a.val i * ξ b j
  have hq (k) : anomaly d u ξ m k = E * ∑ a : Fin m, S a k := by
    unfold anomaly
    rw [dite_eq_left hu]
    rfl
  simp only [hq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let b := m - a.val
  have hab : a.val + b = m := Nat.add_sub_of_le a.isLt.le
  by_cases ha : 0 < a.val
  · have hb : 0 < b := Nat.sub_pos_of_lt a.isLt
    have hr := weighted_mode_product d a.val b ξ s hu hx
    have hm : (m : ℝ) = (a.val : ℝ) + b := by exact_mod_cast hab.symm
    have hnorm := anomaly_mode_normalization d hu ha hb
    dsimp only at hnorm
    rw [← hm] at hnorm
    change -kappa⁻¹ * ((Real.sqrt (2 * d.n) : ℂ) / (32 * Real.pi * I * Y * R)) *
      (Real.sqrt ((m : ℝ) * a.val * b) : ℂ) = L * (-kappa⁻¹) ^ 2 *
        ((Real.sqrt (2 * d.n * a.val * b / (m : ℝ)) : ℂ) * R) at hnorm
    change (∑ k : Fin (d.n * m), -kappa⁻¹ * (E * (S a k * modeSum d m k s u x))) =
      L * (coeff a.val A * coeff b A)
    let hequiv : Fin (d.n * m) ≃ Fin (d.n * (a.val + b)) :=
      finCongr (congrArg (d.n * ·) hab.symm)
    conv_lhs => rw [← Equiv.sum_comp hequiv.symm]
    simp only [A, fieldA, coeff_mk]
    rw [show ∀ f g : ℂ, L * (-kappa⁻¹ * f * (-kappa⁻¹ * g)) =
      (L * (-kappa⁻¹) ^ 2) * (f * g) by intro f g; ring, hr]
    simp only [hR, ← hm, Finset.mul_sum, ← mul_assoc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold S E
    dsimp only
    have hmode : modeSum d m (hequiv.symm k) s u x = modeSum d (a.val + b) k s u x := by
      unfold modeSum
      simp only [hequiv, finCongr_symm, finCongr_apply, Fin.val_cast, hab]
    have hk : (hequiv.symm k).cast (congrArg (d.n * ·) hab.symm) = k :=
      hequiv.apply_symm_apply k
    rw [hk, hmode, ← mul_assoc (-kappa⁻¹ * _), hnorm]
    simp only [Finset.mul_sum, ← mul_assoc, e]
    rfl
  · have hz : a.val = 0 := Nat.eq_zero_of_not_pos ha
    simp [S, hz, hzero]

end FormalNeighborhoods
