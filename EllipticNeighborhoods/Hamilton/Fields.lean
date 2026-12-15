module

public import EllipticNeighborhoods.Analysis.ModeSeries
public import EllipticNeighborhoods.Completion.Solution
public import EllipticNeighborhoods.Theta.Dual

/-! Products of Gaussian modes, and their relation to the theta potential. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Complex Filter PowerSeries Set
open scoped ComplexConjugate

variable {d : Data}

private def modeExponent (d : Data) (m : ℕ) (p : ℤ) (s : ℝ) (u : ℂ) : ℂ :=
  let D : ℂ := d.n * m
  (-kappa * d.τ * (p : ℂ) ^ 2 / (2 * D)) +
    kappa / 2 * D * (d.τ - u) * ((s : ℂ) + (p : ℂ) / D) ^ 2

private theorem mode_eq_exp (d : Data) (m : ℕ) (p : ℤ) (s : ℝ) (u x : ℂ) :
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

private def modeExtension (d : Data) (m : ℕ) (p : ℤ) (s u x : ℂ) : ℂ :=
  let D : ℂ := d.n * m
  (Real.sqrt (2 * d.n * m) : ℂ) * Complex.sqrt (gaussianY d.τ u) *
    Complex.exp ((-kappa * u / (2 * D)) * (p : ℂ) ^ 2 +
      kappa * (d.τ - u) * s * p + kappa / 2 * D * (d.τ - u) * s ^ 2) * x ^ (-p)

private theorem modeExtension_ofReal (d : Data) {m : ℕ} (hm : 0 < m)
    (p : ℤ) (s : ℝ) (u x : ℂ) : modeExtension d m p s u x = mode d m p s u x := by
  have hn : (d.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.hn.ne'
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [mode_eq_exp]
  unfold modeExtension modeExponent
  dsimp only
  have he :
      (-kappa * u / (2 * (d.n * (m : ℂ)))) * (p : ℂ) ^ 2 +
          kappa * (d.τ - u) * (s : ℂ) * p + kappa / 2 * (d.n * (m : ℂ)) * (d.τ - u) * (s : ℂ) ^ 2 =
        -kappa * d.τ * (p : ℂ) ^ 2 / (2 * (d.n * (m : ℂ))) +
          kappa / 2 * (d.n * (m : ℂ)) * (d.τ - u) * ((s : ℂ) + (p : ℂ) / (d.n * (m : ℂ))) ^ 2 := by
    field_simp [hn, hm']
    ring
  rw [he]

private theorem quadratic_re (d : Data) {m : ℕ} (hm : 0 < m) (u : ℂ) :
    (-kappa * u / (2 * d.n * (m : ℂ))).re = Real.pi * u.im / (d.n * m) := by
  have hn : (d.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.hn.ne'
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp [kappa, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.normSq_apply]
  field_simp [hn, hm']

private theorem hasDerivAt_tsum_modePath (d : Data) {m : ℕ} (hm : 0 < m)
    (P : ℤ → Prop) [DecidablePred P]
    {A B S V X : ℂ → ℂ} {U : Set ℂ} {z : ℂ} (hU : IsOpen U) (hz : z ∈ U)
    (hA : DifferentiableOn ℂ A U) (hB : DifferentiableOn ℂ B U)
    (hS : DifferentiableOn ℂ S U) (hV : DifferentiableOn ℂ V U) (hX : DifferentiableOn ℂ X U)
    (hneg : ∀ w ∈ U, (V w).im < 0) (hx : X z ≠ 0) :
    let F (p : ℤ) (w : ℂ) := if P p then (A w + B w * p) *
      modeExtension d m p (S w) (V w) (X w) else 0
    (∀ p, DifferentiableAt ℂ (F p) z) ∧ Summable (fun p ↦ deriv (F p) z) ∧
      HasDerivAt (fun w : ℂ ↦ ∑' p, F p w) (∑' p, deriv (F p) z) z := by
  let N := fun w ↦ (Real.sqrt (2 * d.n * m) : ℂ) * Complex.sqrt (gaussianY d.τ (V w))
  have hN : DifferentiableOn ℂ N U := by
    intro w hw
    exact ((gaussianY_sqrt_deriv ((hneg w hw).trans d.hτ)).differentiableAt
      |>.comp_differentiableWithinAt w (hV w hw)).const_mul _
  have hc : (-kappa * V z / (2 * (d.n * (m : ℂ)))).re < 0 := by
    rw [← mul_assoc, quadratic_re d hm]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos (hneg z hz))
      (mul_pos (by exact_mod_cast d.hn) (by exact_mod_cast hm))
  let α := fun w ↦ -kappa * V w / (2 * (d.n * (m : ℂ)))
  let β := fun w ↦ kappa * (d.τ - V w) * S w
  let γ := fun w ↦ kappa / 2 * (d.n * (m : ℂ)) * (d.τ - V w) * S w ^ 2
  have hα : DifferentiableOn ℂ α U := (hV.const_mul _).div_const _
  have hT : DifferentiableOn ℂ (fun w ↦ d.τ - V w) U := (differentiableOn_const d.τ).sub hV
  have hβ : DifferentiableOn ℂ β U := (hT.const_mul _).mul hS
  have hγ : DifferentiableOn ℂ γ U := (hT.const_mul _).mul (hS.pow 2)
  have h := hasDerivAt_tsum_holomorphicModeTerm P hU hz (hA.mul hN) (hB.mul hN)
    hα hβ hγ hX hc hx
  have he (p : ℤ) :
      holomorphicModeTerm P (A * N) (B * N) α β γ X p =
        fun w ↦ if P p then (A w + B w * p) * modeExtension d m p (S w) (V w) (X w) else 0 := by
    funext w
    unfold holomorphicModeTerm modeExtension
    split_ifs
    · dsimp [N, α, β, γ, Pi.mul_apply]
      ring
    · rfl
  simpa only [he] using h

private theorem hasDerivAt_tsum_mode_s (d : Data) {m : ℕ} (hm : 0 < m)
    (P : ℤ → Prop) [DecidablePred P] (A B : ℂ → ℂ) (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) (s : ℝ) {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    let F (p : ℤ) (t : ℝ) := if P p then (A t + B t * p) * mode d m p t u x else 0
    Summable (fun p ↦ deriv (F p) s) ∧
      HasDerivAt (fun t : ℝ ↦ ∑' p, F p t) (∑' p, deriv (F p) s) s := by
  intro F
  let G (p : ℤ) (w : ℂ) := if P p then (A w + B w * p) * modeExtension d m p w u x else 0
  have hg := hasDerivAt_tsum_modePath d hm P isOpen_univ
    (mem_univ (s : ℂ)) hA.differentiableOn hB.differentiableOn differentiableOn_id
    (differentiableOn_const u) (differentiableOn_const x) (fun _ _ ↦ hu) hx
  change (∀ p, DifferentiableAt ℂ (G p) (s : ℂ)) ∧
    Summable (fun p ↦ deriv (G p) (s : ℂ)) ∧
    HasDerivAt (fun w : ℂ ↦ ∑' p, G p w) (∑' p, deriv (G p) (s : ℂ)) (s : ℂ) at hg
  have hFG (p : ℤ) : F p = fun t : ℝ ↦ G p t := by
    funext t
    simp only [F, G, modeExtension_ofReal d hm]
  have hd (p : ℤ) : deriv (F p) s = deriv (G p) (s : ℂ) := by
    rw [hFG]
    exact ((hg.1 p).hasDerivAt.comp_ofReal).deriv
  simp only [hd]
  refine ⟨hg.2.1, ?_⟩
  have hs := hg.2.2.comp_ofReal
  change HasDerivAt (fun t : ℝ ↦ ∑' p, G p t) _ s at hs
  have he : (fun t : ℝ ↦ ∑' p, G p t) = fun t : ℝ ↦ ∑' p, F p t := by
    funext t
    exact tsum_congr fun p ↦ (congrFun (hFG p) t).symm
  rwa [← he]

private theorem hasDerivAt_tsum_mode_u (d : Data) {m : ℕ} (hm : 0 < m)
    (P : ℤ → Prop) [DecidablePred P] (A B : ℂ → ℂ)
    (hA : DifferentiableOn ℂ A {u : ℂ | u.im < 0})
    (hB : DifferentiableOn ℂ B {u : ℂ | u.im < 0}) (s : ℝ) {u x : ℂ}
    (hu : u.im < 0) (hx : x ≠ 0) :
    let F (p : ℤ) (v : ℂ) := if P p then (A v + B v * p) * mode d m p s v x else 0
    Summable (fun p ↦ deriv (F p) u) ∧
      HasDerivAt (fun v : ℂ ↦ ∑' p, F p v) (∑' p, deriv (F p) u) u := by
  have hU : IsOpen {v : ℂ | v.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hg := hasDerivAt_tsum_modePath d hm P hU hu hA hB
    (differentiableOn_const (s : ℂ)) differentiableOn_id (differentiableOn_const x)
    (fun _ hw ↦ hw) hx
  exact (by simpa only [modeExtension_ofReal d hm, id_eq] using hg.2)

private theorem hasDerivAt_tsum_mode_x (d : Data) {m : ℕ} (hm : 0 < m)
    (P : ℤ → Prop) [DecidablePred P] (A B : ℂ) (s : ℝ) {u x : ℂ}
    (hu : u.im < 0) (hx : x ≠ 0) :
    let F (p : ℤ) (w : ℂ) := if P p then (A + B * p) * mode d m p s u w else 0
    Summable (fun p ↦ deriv (F p) x) ∧
      HasDerivAt (fun w : ℂ ↦ ∑' p, F p w) (∑' p, deriv (F p) x) x := by
  have hg := hasDerivAt_tsum_modePath d hm P isOpen_univ (mem_univ x)
    (differentiableOn_const A) (differentiableOn_const B) (differentiableOn_const (s : ℂ))
    (differentiableOn_const u) differentiableOn_id (fun _ _ ↦ hu) hx
  exact (by simpa only [modeExtension_ofReal d hm, id_eq] using hg.2)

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

private def residueMode (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ) (u x : ℂ) (p : ℤ) :
    ℂ := if p % (↑(d.n * m) : ℤ) = j.val then mode d m p s u x else 0

private theorem summable_norm_residueMode (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ)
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

def residueFlux (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ) (u x : ℂ) (p : ℤ) :
    ℂ := if p % (↑(d.n * m) : ℤ) = j.val then modeFlux d m p s u x else 0

/-- Sum of flux modes at one residue class. -/
def modeFluxSum (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ) (u x : ℂ) : ℂ :=
  ∑' p : ℤ, residueFlux d m j s u x p

theorem coeff_fieldA (d : Data) (ξ : Walls d) (m : ℕ) (s : ℝ) (u x : ℂ) :
    coeff m (fieldA d ξ s u x) = -kappa⁻¹ * ∑ j : Fin (d.n * m), ξ m j * modeSum d m j s u x :=
  coeff_mk m _

theorem coeff_fieldU (d : Data) (ξ : Walls d) (m : ℕ) (s : ℝ) (u x : ℂ) :
    coeff m (fieldU d ξ s u x) = -kappa⁻¹ * ∑ j : Fin (d.n * m), ξ m j * modeFluxSum d m j s u x :=
  coeff_mk m _

private theorem level_pos_of_index (d : Data) {m : ℕ} (j : Fin (d.n * m)) : 0 < m :=
  Nat.pos_of_ne_zero fun he ↦ by
    simp [he] at j
    exact Fin.elim0 j

private theorem hasDerivAt_modeSum_s (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    Summable (fun p ↦ deriv (fun t : ℝ ↦ residueMode d m j t u x p) s) ∧
      HasDerivAt (fun t : ℝ ↦ modeSum d m j t u x)
        (∑' p, deriv (fun t : ℝ ↦ residueMode d m j t u x p) s) s := by
  have h := hasDerivAt_tsum_mode_s d (level_pos_of_index d j)
    (fun p ↦ p % (↑(d.n * m) : ℤ) = j.val) (fun _ ↦ 1) (fun _ ↦ 0)
    (differentiable_const _) (differentiable_const _) s hu hx
  simpa only [zero_mul, add_zero, one_mul, modeSum, residueMode] using h

private theorem hasDerivAt_modeSum_x (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    Summable (fun p ↦ deriv (fun w : ℂ ↦ residueMode d m j s u w p) x) ∧
      HasDerivAt (fun w : ℂ ↦ modeSum d m j s u w)
        (∑' p, deriv (fun w : ℂ ↦ residueMode d m j s u w p) x) x := by
  have h := hasDerivAt_tsum_mode_x d (level_pos_of_index d j)
    (fun p ↦ p % (↑(d.n * m) : ℤ) = j.val) 1 0 s hu hx
  simpa only [zero_mul, add_zero, one_mul, modeSum, residueMode] using h

private theorem hasDerivAt_modeSum_u (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    Summable (fun p ↦ deriv (fun v : ℂ ↦ residueMode d m j s v x p) u) ∧
      HasDerivAt (fun v : ℂ ↦ modeSum d m j s v x)
        (∑' p, deriv (fun v : ℂ ↦ residueMode d m j s v x p) u) u := by
  have h := hasDerivAt_tsum_mode_u d (level_pos_of_index d j)
    (fun p ↦ p % (↑(d.n * m) : ℤ) = j.val) (fun _ ↦ 1) (fun _ ↦ 0)
    (differentiableOn_const _) (differentiableOn_const _) s hu hx
  simpa only [zero_mul, add_zero, one_mul, modeSum, residueMode] using h

private theorem modeFlux_affine (d : Data) (m : ℕ) (p : ℤ) (s : ℝ) (u x : ℂ) :
    modeFlux d m p s u x =
      (-(s : ℂ) / (2 * (d.τ - u)) +
        (-(1 : ℂ) / ((d.n * m) * (2 * (d.τ - u)))) * (p : ℂ)) * mode d m p s u x := by
  simp only [modeFlux, div_eq_mul_inv, mul_inv]
  ring

private theorem hasDerivAt_modeFluxSum_s (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    Summable (fun p ↦ deriv (fun t : ℝ ↦ residueFlux d m j t u x p) s) ∧
      HasDerivAt (fun t : ℝ ↦ modeFluxSum d m j t u x)
        (∑' p, deriv (fun t : ℝ ↦ residueFlux d m j t u x p) s) s := by
  have hA : Differentiable ℂ (fun w : ℂ ↦ -w / (2 * (d.τ - u))) := differentiable_id.neg.div_const _
  have h := hasDerivAt_tsum_mode_s d (level_pos_of_index d j)
    (fun p ↦ p % (↑(d.n * m) : ℤ) = j.val) (fun w : ℂ ↦ -w / (2 * (d.τ - u)))
    (fun _ : ℂ ↦ -(1 : ℂ) / ((d.n * m) * (2 * (d.τ - u))))
    hA (differentiable_const _) s hu hx
  simpa only [modeFluxSum, residueFlux, modeFlux_affine] using h

private theorem hasDerivAt_modeFluxSum_x (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    Summable (fun p ↦ deriv (fun w : ℂ ↦ residueFlux d m j s u w p) x) ∧
      HasDerivAt (fun w : ℂ ↦ modeFluxSum d m j s u w)
        (∑' p, deriv (fun w : ℂ ↦ residueFlux d m j s u w p) x) x := by
  have h := hasDerivAt_tsum_mode_x d (level_pos_of_index d j)
    (fun p ↦ p % (↑(d.n * m) : ℤ) = j.val) (-(s : ℂ) / (2 * (d.τ - u)))
    (-(1 : ℂ) / ((d.n * m) * (2 * (d.τ - u)))) s hu hx
  simpa only [modeFluxSum, residueFlux, modeFlux_affine] using h

theorem modeSum_heat_equation (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    HasDerivAt (fun v : ℂ ↦ modeSum d m j s v x)
      (deriv (fun t : ℝ ↦ modeFluxSum d m j t u x) s) u := by
  rw [(hasDerivAt_modeFluxSum_s d m j s hu hx).2.deriv]
  refine (hasDerivAt_modeSum_u d m j s hu hx).2.congr_deriv ?_
  refine tsum_congr fun p ↦ ?_
  by_cases hp : p % (↑(d.n * m) : ℤ) = j.val
  · simp only [residueFlux, residueMode, hp, ↓reduceIte]
    exact (mode_hasDerivAt_u d m p s hu x).deriv
  · simp only [residueFlux, residueMode, hp, ↓reduceIte, deriv_const]

private theorem summable_residueFlux (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    Summable fun p ↦ residueFlux d m j s u x p := by
  let A := -(s : ℂ) / (2 * (d.τ - u))
  let B := -(1 : ℂ) / ((d.n * m) * (2 * (d.τ - u)))
  have h := (summable_modes (d := d) (level_pos_of_index d j) s hu hx 1).mul_left (‖A‖ + ‖B‖)
  refine (h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_).of_norm
  simp only [residueFlux]
  split_ifs
  · rw [modeFlux_affine, norm_mul]
    have hp : ‖(p : ℂ)‖ = |(p : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have hAB : ‖A + B * p‖ ≤ (‖A‖ + ‖B‖) * (1 + |(p : ℝ)|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hp]
      nlinarith [mul_nonneg (norm_nonneg A) (abs_nonneg (p : ℝ)), norm_nonneg B]
    change ‖A + B * p‖ * ‖mode d m p s u x‖ ≤ _
    rw [← mul_assoc, pow_one]
    gcongr
  · simp only [norm_zero]
    positivity

/-- The horizontal equations survive summation over a residue class. -/
theorem modeSum_horizontal_equations (d : Data) (m : ℕ) (j : Fin (d.n * m)) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    (kappa * logarithmicDeriv (fun w ↦ modeSum d m j s u w) x +
        (d.τ - u)⁻¹ * deriv (fun t : ℝ ↦ modeSum d m j t u x) s =
      kappa * (d.n * m) * s * modeSum d m j s u x) ∧
    (kappa * logarithmicDeriv (fun w ↦ modeFluxSum d m j s u w) x +
        (d.τ - u)⁻¹ * deriv (fun t : ℝ ↦ modeFluxSum d m j t u x) s =
      kappa * (d.n * m) * s * modeFluxSum d m j s u x -
        modeSum d m j s u x / (2 * (d.τ - u) ^ 2)) := by
  let T := d.τ - u
  let C := kappa * (d.n * (m : ℂ)) * (s : ℂ)
  let Q : ℂ := (2 * T ^ 2)⁻¹
  have hA := (summable_norm_iff.mp (summable_norm_residueMode d m j s hu hx)).hasSum
  have hB := (summable_residueFlux d m j s hu hx).hasSum
  have hxA := hasDerivAt_modeSum_x d m j s hu hx
  have hsA := hasDerivAt_modeSum_s d m j s hu hx
  have hxB := hasDerivAt_modeFluxSum_x d m j s hu hx
  have hsB := hasDerivAt_modeFluxSum_s d m j s hu hx
  have hxA' := ((hxA.1.hasSum.mul_left x).mul_left kappa)
  have hxB' := ((hxB.1.hasSum.mul_left x).mul_left kappa)
  have hlA := hxA'.add (hsA.1.hasSum.mul_left T⁻¹)
  have hlB := hxB'.add (hsB.1.hasSum.mul_left T⁻¹)
  have hrA := hA.mul_left C
  have hrB := (hB.mul_left C).sub (hA.mul_right Q)
  constructor
  · rw [logarithmicDeriv, hxA.2.deriv, hsA.2.deriv]
    refine hlA.unique (hrA.congr_fun fun p ↦ ?_)
    by_cases hp : p % (↑(d.n * m) : ℤ) = j.val
    · simpa only [residueMode, hp, ↓reduceIte, C, T, logarithmicDeriv] using
        (mode_horizontal_equations d (level_pos_of_index d j) p s hu hx).1
    · simp only [residueMode, hp, ↓reduceIte, deriv_const, mul_zero, add_zero]
  · rw [logarithmicDeriv, hxB.2.deriv, hsB.2.deriv, div_eq_mul_inv]
    refine hlB.unique (hrB.congr_fun fun p ↦ ?_)
    by_cases hp : p % (↑(d.n * m) : ℤ) = j.val
    · simpa only [residueMode, residueFlux, hp, ↓reduceIte, C, T, Q, logarithmicDeriv, div_eq_mul_inv] using
        (mode_horizontal_equations d (level_pos_of_index d j) p s hu hx).2
    · simp only [residueMode, residueFlux, hp, ↓reduceIte, deriv_const, mul_zero, zero_mul,
        add_zero, sub_self]

private theorem deriv_weightedSum {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    [Fintype ι] (C : ℂ) (ξ : ι → ℂ) (F : ι → 𝕜 → ℂ) (z : 𝕜)
    (h : ∀ j, DifferentiableAt 𝕜 (F j) z) :
    deriv (fun w : 𝕜 ↦ C * ∑ j, ξ j * F j w) z = C * ∑ j, ξ j * deriv (F j) z :=
  ((HasDerivAt.fun_sum fun j _ ↦ ((h j).hasDerivAt).const_mul (ξ j)).const_mul C).deriv

theorem field_horizontal_equations (d : Data) (ξ : Walls d) (m : ℕ) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    (kappa * logarithmicDeriv (fun w ↦ coeff m (fieldA d ξ s u w)) x +
        (d.τ - u)⁻¹ * deriv (fun t : ℝ ↦ coeff m (fieldA d ξ t u x)) s =
      kappa * (d.n * m) * s * coeff m (fieldA d ξ s u x)) ∧
    (kappa * logarithmicDeriv (fun w ↦ coeff m (fieldU d ξ s u w)) x +
        (d.τ - u)⁻¹ * deriv (fun t : ℝ ↦ coeff m (fieldU d ξ t u x)) s =
      kappa * (d.n * m) * s * coeff m (fieldU d ξ s u x) -
        coeff m (fieldA d ξ s u x) / (2 * (d.τ - u) ^ 2)) := by
  let T := d.τ - u
  let C := kappa * (d.n * (m : ℂ)) * (s : ℂ)
  let Q : ℂ := (2 * T ^ 2)⁻¹
  let Ax (j : Fin (d.n * m)) (w : ℂ) := modeSum d m j s u w
  let As (j : Fin (d.n * m)) (t : ℝ) := modeSum d m j t u x
  let Ux (j : Fin (d.n * m)) (w : ℂ) := modeFluxSum d m j s u w
  let Us (j : Fin (d.n * m)) (t : ℝ) := modeFluxSum d m j t u x
  have hAx j : DifferentiableAt ℂ (Ax j) x := (hasDerivAt_modeSum_x d m j s hu hx).2.differentiableAt
  have hAs j : DifferentiableAt ℝ (As j) s := (hasDerivAt_modeSum_s d m j s hu hx).2.differentiableAt
  have hUx j : DifferentiableAt ℂ (Ux j) x := (hasDerivAt_modeFluxSum_x d m j s hu hx).2.differentiableAt
  have hUs j : DifferentiableAt ℝ (Us j) s := (hasDerivAt_modeFluxSum_s d m j s hu hx).2.differentiableAt
  have hrows j := modeSum_horizontal_equations d m j s hu hx
  simp only [coeff_fieldA, coeff_fieldU, div_eq_mul_inv]
  change (kappa * logarithmicDeriv (fun w ↦ -kappa⁻¹ * ∑ j, ξ m j * Ax j w) x +
      T⁻¹ * deriv (fun t : ℝ ↦ -kappa⁻¹ * ∑ j, ξ m j * As j t) s =
        C * (-kappa⁻¹ * ∑ j, ξ m j * Ax j x)) ∧
    (kappa * logarithmicDeriv (fun w ↦ -kappa⁻¹ * ∑ j, ξ m j * Ux j w) x +
      T⁻¹ * deriv (fun t : ℝ ↦ -kappa⁻¹ * ∑ j, ξ m j * Us j t) s =
        C * (-kappa⁻¹ * ∑ j, ξ m j * Ux j x) - (-kappa⁻¹ * ∑ j, ξ m j * Ax j x) * Q)
  constructor
  · rw [logarithmicDeriv, deriv_weightedSum _ _ _ _ hAx, deriv_weightedSum _ _ _ _ hAs]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      _ = (-kappa⁻¹ * ξ m j) * (kappa * logarithmicDeriv (Ax j) x + T⁻¹ * deriv (As j) s) := by
        unfold logarithmicDeriv
        ring
      _ = _ := by
        rw [show kappa * logarithmicDeriv (Ax j) x + T⁻¹ * deriv (As j) s = C * Ax j x from (hrows j).1]
        ring
  · rw [logarithmicDeriv, deriv_weightedSum _ _ _ _ hUx, deriv_weightedSum _ _ _ _ hUs]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      _ = (-kappa⁻¹ * ξ m j) * (kappa * logarithmicDeriv (Ux j) x + T⁻¹ * deriv (Us j) s) := by
        unfold logarithmicDeriv
        ring
      _ = _ := by
        have hr : kappa * logarithmicDeriv (Ux j) x + T⁻¹ * deriv (Us j) s =
            C * Ux j x - Ax j x * Q := (hrows j).2
        rw [hr]
        ring

theorem field_vertical_equation (d : Data) {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    (m : ℕ) (s : ℝ) {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    HasDerivAt (fun v ↦ coeff m (fieldA d (H v) s v x))
      (deriv (fun t : ℝ ↦ coeff m (fieldU d (H u) t u x)) s +
        coeff m (fieldA d (H u) s u x * euler (fieldA d (H u) s u x)) /
          (2 * (d.τ - u) ^ 2)) u := by
  let F (j : Fin (d.n * m)) (t : ℝ) := modeFluxSum d m j t u x
  have hF j : DifferentiableAt ℝ (F j) s := (hasDerivAt_modeFluxSum_s d m j s hu hx).2.differentiableAt
  have hD (j : Fin (d.n * m)) := (hH.equation m j u hu).mul (modeSum_heat_equation d m j s hu hx)
  have hprod := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (d.n * m)))) (fun j _ ↦ hD j)).const_mul (-kappa⁻¹)
  simp only [coeff_fieldA, coeff_fieldU]
  change HasDerivAt (fun v ↦ -kappa⁻¹ * ∑ j, H v m j * modeSum d m j s v x)
    (deriv (fun t : ℝ ↦ -kappa⁻¹ * ∑ j, H u m j * F j t) s + _) u
  refine hprod.congr_deriv ?_
  rw [deriv_weightedSum _ _ _ _ hF, ← field_anomaly_quadratic d (H u) s m hu hx, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change anomaly d u (H u) m j * modeSum d m j s u x + H u m j * deriv (F j) s =
    H u m j * deriv (F j) s + anomaly d u (H u) m j * modeSum d m j s u x
  exact add_comm _ _

theorem fields_pde (d : Data) {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    (m : ℕ) (s : ℝ) {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    let A := fun t v w ↦ fieldA d (H v) t v w
    let U := fun t v w ↦ fieldU d (H v) t v w
    (kappa * logarithmicDeriv (fun w ↦ coeff m (A s u w)) x +
        (d.τ - u)⁻¹ * deriv (fun t : ℝ ↦ coeff m (A t u x)) s =
      kappa * (d.n * m) * s * coeff m (A s u x)) ∧
    (kappa * logarithmicDeriv (fun w ↦ coeff m (U s u w)) x +
        (d.τ - u)⁻¹ * deriv (fun t : ℝ ↦ coeff m (U t u x)) s =
      kappa * (d.n * m) * s * coeff m (U s u x) -
        coeff m (A s u x) / (2 * (d.τ - u) ^ 2)) ∧
    HasDerivAt (fun v ↦ coeff m (A s v x))
      (deriv (fun t : ℝ ↦ coeff m (U t u x)) s +
        coeff m (A s u x * euler (A s u x)) / (2 * (d.τ - u) ^ 2)) u :=
  ⟨(field_horizontal_equations d (H u) m s hu hx).1,
    (field_horizontal_equations d (H u) m s hu hx).2, field_vertical_equation d hH m s hu hx⟩

theorem differentiableAt_fieldA_s (d : Data) (ξ : Walls d) (m : ℕ) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun t : ℝ ↦ coeff m (fieldA d ξ t u x)) s := by
  simp only [coeff_fieldA]
  exact (DifferentiableAt.fun_sum fun j _ ↦
    (hasDerivAt_modeSum_s d m j s hu hx).2.differentiableAt.const_mul _).const_mul _

theorem differentiableAt_fieldU_s (d : Data) (ξ : Walls d) (m : ℕ) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun t : ℝ ↦ coeff m (fieldU d ξ t u x)) s := by
  simp only [coeff_fieldU]
  exact (DifferentiableAt.fun_sum fun j _ ↦
    (hasDerivAt_modeFluxSum_s d m j s hu hx).2.differentiableAt.const_mul _).const_mul _

theorem differentiableAt_fieldA_x (d : Data) (ξ : Walls d) (m : ℕ) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    DifferentiableAt ℂ (fun w : ℂ ↦ coeff m (fieldA d ξ s u w)) x := by
  simp only [coeff_fieldA]
  exact (DifferentiableAt.fun_sum fun j _ ↦
    (hasDerivAt_modeSum_x d m j s hu hx).2.differentiableAt.const_mul _).const_mul _

theorem differentiableAt_fieldU_x (d : Data) (ξ : Walls d) (m : ℕ) (s : ℝ)
    {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    DifferentiableAt ℂ (fun w : ℂ ↦ coeff m (fieldU d ξ s u w)) x := by
  simp only [coeff_fieldU]
  exact (DifferentiableAt.fun_sum fun j _ ↦
    (hasDerivAt_modeFluxSum_x d m j s hu hx).2.differentiableAt.const_mul _).const_mul _

private theorem analyticAt_tsum_modePath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (d : Data) {m : ℕ} (hm : 0 < m)
    (P : ℤ → Prop) [DecidablePred P]
    {A B S V X : E → ℂ} {U : Set E} {z : E} (hU : IsOpen U) (hz : z ∈ U)
    (hA : DifferentiableOn ℂ A U) (hB : DifferentiableOn ℂ B U)
    (hS : DifferentiableOn ℂ S U) (hV : DifferentiableOn ℂ V U) (hX : DifferentiableOn ℂ X U)
    (hneg : ∀ w ∈ U, (V w).im < 0) (hx : X z ≠ 0) :
    let F (p : ℤ) (w : E) := if P p then (A w + B w * p) *
      modeExtension d m p (S w) (V w) (X w) else 0
    AnalyticAt ℂ (fun w : E ↦ ∑' p, F p w) z := by
  let N := fun w ↦ (Real.sqrt (2 * d.n * m) : ℂ) * Complex.sqrt (gaussianY d.τ (V w))
  have hN : DifferentiableOn ℂ N U := by
    intro w hw
    exact ((gaussianY_sqrt_deriv ((hneg w hw).trans d.hτ)).differentiableAt
      |>.comp_differentiableWithinAt w (hV w hw)).const_mul _
  have hc : (-kappa * V z / (2 * (d.n * (m : ℂ)))).re < 0 := by
    rw [← mul_assoc, quadratic_re d hm]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos (hneg z hz))
      (mul_pos (by exact_mod_cast d.hn) (by exact_mod_cast hm))
  let α := fun w ↦ -kappa * V w / (2 * (d.n * (m : ℂ)))
  let β := fun w ↦ kappa * (d.τ - V w) * S w
  let γ := fun w ↦ kappa / 2 * (d.n * (m : ℂ)) * (d.τ - V w) * S w ^ 2
  have hα : DifferentiableOn ℂ α U := by
    simpa only [α, div_eq_mul_inv] using (hV.const_mul (-kappa)).mul_const (2 * (d.n * (m : ℂ)))⁻¹
  have hT : DifferentiableOn ℂ (fun w ↦ d.τ - V w) U := (differentiableOn_const d.τ).sub hV
  have hβ : DifferentiableOn ℂ β U := (hT.const_mul _).mul hS
  have hγ : DifferentiableOn ℂ γ U := (hT.const_mul _).mul (hS.pow 2)
  have h := analyticAt_tsum_holomorphicModeTerm P hU hz (hA.mul hN) (hB.mul hN)
    hα hβ hγ hX hc hx
  have he (p : ℤ) :
      holomorphicModeTerm P (A * N) (B * N) α β γ X p =
        fun w ↦ if P p then (A w + B w * p) * modeExtension d m p (S w) (V w) (X w) else 0 := by
    funext w
    unfold holomorphicModeTerm modeExtension
    split_ifs
    · dsimp [N, α, β, γ, Pi.mul_apply]
      ring
    · rfl
  simpa only [he] using h


/-- Extend each mode sum to complex values of the center parameter, and allow an affine
weight in the integer index. -/
private def extendedModeSum (d : Data) (m : ℕ) (j : Fin (d.n * m))
    (A B : ℂ × ℂ × ℂ → ℂ) (w : ℂ × ℂ × ℂ) : ℂ :=
  ∑' p : ℤ, if p % (↑(d.n * m) : ℤ) = j.val then
    (A w + B w * p) * modeExtension d m p w.1 w.2.1 w.2.2 else 0

private def fieldDomain : Set (ℂ × ℂ × ℂ) := {w | w.2.1.im < 0}

private theorem isOpen_fieldDomain : IsOpen fieldDomain :=
  isOpen_lt (Complex.continuous_im.comp continuous_snd.fst) continuous_const

private theorem analyticAt_extendedModeSum (d : Data) (m : ℕ) (j : Fin (d.n * m))
    {A B : ℂ × ℂ × ℂ → ℂ} (hA : DifferentiableOn ℂ A fieldDomain)
    (hB : DifferentiableOn ℂ B fieldDomain) {w : ℂ × ℂ × ℂ} (hw : w ∈ fieldDomain)
    (hx : w.2.2 ≠ 0) : AnalyticAt ℂ (extendedModeSum d m j A B) w :=
  analyticAt_tsum_modePath d (level_pos_of_index d j)
    (fun p ↦ p % (↑(d.n * m) : ℤ) = j.val) isOpen_fieldDomain hw hA hB
    differentiable_fst.differentiableOn differentiable_snd.fst.differentiableOn
    differentiable_snd.snd.differentiableOn (fun _ hw' ↦ hw') hx

private theorem fieldDomain_period_ne (d : Data) {w : ℂ × ℂ × ℂ} (hw : w ∈ fieldDomain) :
    d.τ - w.2.1 ≠ 0 := by
  change w.2.1.im < 0 at hw
  intro h
  have he := congrArg Complex.im (sub_eq_zero.mp h)
  linarith [d.hτ]

private def fluxA (d : Data) (w : ℂ × ℂ × ℂ) : ℂ := -w.1 / (2 * (d.τ - w.2.1))
private def fluxB (d : Data) (m : ℕ) (w : ℂ × ℂ × ℂ) : ℂ :=
  -(1 : ℂ) / ((d.n * m) * (2 * (d.τ - w.2.1)))

private theorem differentiableOn_period (d : Data) :
    DifferentiableOn ℂ (fun w : ℂ × ℂ × ℂ ↦ 2 * (d.τ - w.2.1)) fieldDomain :=
  (((differentiableOn_const _).sub differentiable_snd.fst.differentiableOn).const_mul _)

private theorem differentiableOn_fluxA (d : Data) : DifferentiableOn ℂ (fluxA d) fieldDomain := by
  unfold fluxA
  simp only [div_eq_mul_inv]
  exact differentiable_fst.differentiableOn.neg.mul
    ((differentiableOn_period d).inv
      (fun _ hw ↦ mul_ne_zero (by norm_num) (fieldDomain_period_ne d hw)))

private theorem differentiableOn_fluxB (d : Data) (m : ℕ) (j : Fin (d.n * m)) :
    DifferentiableOn ℂ (fluxB d m) fieldDomain := by
  unfold fluxB
  simp only [div_eq_mul_inv]
  exact
    (((differentiableOn_period d).const_mul ((d.n : ℂ) * m)).inv
      (fun _ hw ↦ mul_ne_zero
        (mul_ne_zero (Nat.cast_ne_zero.mpr d.hn.ne') (Nat.cast_ne_zero.mpr (level_pos_of_index d j).ne'))
        (mul_ne_zero (by norm_num) (fieldDomain_period_ne d hw)))).const_mul (-(1 : ℂ))

/-- The extension of a field coefficient to complex values of the center parameter. -/
@[no_expose] def extendedFieldA (d : Data) (H : ℂ → Walls d) (m : ℕ) (w : ℂ × ℂ × ℂ) : ℂ :=
  -kappa⁻¹ * ∑ j : Fin (d.n * m), H w.2.1 m j * extendedModeSum d m j 1 0 w

/-- The flux coefficient with complex values of the center parameter. -/
@[no_expose] def extendedFieldU (d : Data) (H : ℂ → Walls d) (m : ℕ) (w : ℂ × ℂ × ℂ) : ℂ :=
  -kappa⁻¹ * ∑ j : Fin (d.n * m), H w.2.1 m j * extendedModeSum d m j (fluxA d) (fluxB d m) w

@[simp] theorem extendedFieldA_zero (d : Data) (H : ℂ → Walls d) (w : ℂ × ℂ × ℂ) :
    extendedFieldA d H 0 w = 0 := by
  simp [extendedFieldA]

@[simp] theorem extendedFieldU_zero (d : Data) (H : ℂ → Walls d) (w : ℂ × ℂ × ℂ) :
    extendedFieldU d H 0 w = 0 := by
  simp [extendedFieldU]

theorem extendedFieldA_ofReal (d : Data) (H : ℂ → Walls d) (m : ℕ) (s : ℝ) (u x : ℂ) :
    extendedFieldA d H m (s,u,x) = coeff m (fieldA d (H u) s u x) := by
  rw [extendedFieldA, coeff_fieldA]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [extendedModeSum, Pi.one_apply, Pi.zero_apply, zero_mul, add_zero, one_mul,
    modeExtension_ofReal d (level_pos_of_index d j), modeSum]

theorem extendedFieldU_ofReal (d : Data) (H : ℂ → Walls d) (m : ℕ) (s : ℝ) (u x : ℂ) :
    extendedFieldU d H m (s,u,x) = coeff m (fieldU d (H u) s u x) := by
  rw [extendedFieldU, coeff_fieldU]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [extendedModeSum, fluxA, fluxB, modeExtension_ofReal d (level_pos_of_index d j),
    modeFluxSum, residueFlux, modeFlux_affine]

theorem analyticAt_extendedFields (d : Data) {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    (m : ℕ) (w : ℂ × ℂ × ℂ) (hu : w.2.1.im < 0) (hx : w.2.2 ≠ 0) :
    AnalyticAt ℂ (extendedFieldA d H m) w ∧ AnalyticAt ℂ (extendedFieldU d H m) w := by
  have hWall (j : Fin (d.n * m)) : AnalyticAt ℂ (fun v : ℂ × ℂ × ℂ ↦ H v.2.1 m j) w := by
    have hd : DifferentiableOn ℂ (fun u ↦ H u m j) {u : ℂ | u.im < 0} :=
      fun u hu' ↦ (hH.equation m j u hu').differentiableAt.differentiableWithinAt
    have hs : AnalyticAt ℂ (fun v : ℂ × ℂ × ℂ ↦ v.2) w := analyticAt_snd
    have hf : AnalyticAt ℂ (fun v : ℂ × ℂ ↦ v.1) w.2 := analyticAt_fst
    have hp : AnalyticAt ℂ (fun v : ℂ × ℂ × ℂ ↦ v.2.1) w := hf.comp hs
    exact (hd.analyticAt ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hu)).comp (x := w) hp
  constructor
  · unfold extendedFieldA
    apply analyticAt_const.mul
    change AnalyticAt ℂ (fun v ↦ ∑ j : Fin (d.n * m), H v.2.1 m j *
      extendedModeSum d m j (fun _ ↦ 1) (fun _ ↦ 0) v) w
    convert (Finset.analyticAt_sum Finset.univ fun j _ ↦
      (hWall j).mul (analyticAt_extendedModeSum d m j
        (differentiableOn_const 1) (differentiableOn_const 0) hu hx)) using 1
    ext q
    simp only [Finset.sum_apply, Pi.mul_apply]
  · unfold extendedFieldU
    apply analyticAt_const.mul
    convert (Finset.analyticAt_sum Finset.univ fun j _ ↦
      (hWall j).mul (analyticAt_extendedModeSum d m j
        (differentiableOn_fluxA d) (differentiableOn_fluxB d m j) hu hx)) using 1
    ext q
    simp only [Finset.sum_apply, Pi.mul_apply]

end EllipticNeighborhoods
