module

public import FormalNeighborhoods.Harmonic.Hamilton.Fields.Modes

/-! Differential equations for the Gaussian fields and their analytic extension in the center. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open Complex Filter PowerSeries Set
open scoped ComplexConjugate

variable {d : Data}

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

/-- The flux of one integral mode, retained only when it lies in the prescribed theta residue class.
-/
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

end FormalNeighborhoods
