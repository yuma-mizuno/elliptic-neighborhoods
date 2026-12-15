module

public import EllipticNeighborhoods.Formal.Raising
public import EllipticNeighborhoods.Geometry.Comparison
public import EllipticNeighborhoods.Geometry.Sections
public import EllipticNeighborhoods.Walls.Difference

/-! The deck action and the leading degree of wall normalization. -/
public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries

theorem coeff_deckStep (d : Data) (F : Series) (m : ℕ) (z : ℂ) :
    coeff m (deckPull d (0, 1) F) z = d.factor (0, 1) z ^ m * coeff m F (z + d.τ) := by
  simp [deckPull, Data.shift]

theorem EqBelow.deckPull {k : ℕ} {F G : Series} (h : EqBelow k F G)
    (d : Data) (l : ℤ × ℤ) :
    EqBelow k (EllipticNeighborhoods.deckPull d l F) (EllipticNeighborhoods.deckPull d l G) := by
  intro j hj
  rw [EllipticNeighborhoods.deckPull, EllipticNeighborhoods.deckPull, coeff_mk, coeff_mk, h j hj]

theorem deckPull_zero (d : Data) (l : ℤ × ℤ) : deckPull d l 0 = 0 := by
  ext j z
  simp [deckPull]

theorem deckPull_add (d : Data) (l : ℤ × ℤ) (F G : Series) :
    deckPull d l (F + G) = deckPull d l F + deckPull d l G := by
  ext j z
  simp only [deckPull, coeff_mk, map_add, Pi.add_apply, mul_add]

theorem deckPull_sub (d : Data) (l : ℤ × ℤ) (F G : Series) :
    deckPull d l (F - G) = deckPull d l F - deckPull d l G := by
  ext j z
  simp only [deckPull, coeff_mk, map_sub, Pi.sub_apply, mul_sub]

theorem deckPull_C_const (d : Data) (l : ℤ × ℤ) (a : ℂ) :
    deckPull d l (C (fun _ ↦ a)) = C (fun _ ↦ a) := by
  ext j z
  cases j <;> simp [deckPull, coeff_C]

theorem deckPull_euler (d : Data) (l : ℤ × ℤ) (F : Series) :
    euler (deckPull d l F) = deckPull d l (euler F) := by
  ext j z
  simp only [deckPull, coeff_euler, coeff_mk, Pi.mul_apply, Pi.natCast_apply]
  ring

theorem factor_step (d : Data) (z : ℂ) :
    d.factor (0, 1) z = Complex.exp (-(kappa * d.n) * (d.τ / 2 + z)) := by
  rw [Data.factor, TauCeti.thetaFactor_zero_one]
  simp only [Complex.ofReal_zero, mul_zero, zero_sub, Int.cast_natCast]
  unfold kappa
  congr 1
  ring

theorem entire_deckStep (d : Data) {F : Series} (hF : Entire F) : Entire (deckPull d (0, 1) F) := by
  intro j z
  have h : AnalyticAt ℂ (fun w : ℂ ↦ d.factor (0, 1) w ^ j) z := by
    simp only [factor_step]
    fun_prop
  rw [show coeff j (deckPull d (0, 1) F) = _ from funext (coeff_deckStep d F j)]
  exact h.mul ((hF j (z + d.τ)).comp (f := fun w ↦ w + d.τ)
    (analyticAt_id.fun_add analyticAt_const))

theorem dz_deckStep (d : Data) {F : Series} (hF : Entire F) :
    dz (deckPull d (0, 1) F) = deckPull d (0, 1) (dz F) -
        C (fun _ ↦ kappa * d.n) * euler (deckPull d (0, 1) F) := by
  ext j z
  rw [coeff_dz, show coeff j (deckPull d (0, 1) F) = _ from funext (coeff_deckStep d F j)]
  have hfactor (w : ℂ) : d.factor (0, 1) w ^ j =
      Complex.exp (-(kappa * d.n * j) * (d.τ / 2 + w)) := by
    rw [factor_step, ← Complex.exp_mul_natCast]
    congr 1
    ring
  simp only [hfactor, map_sub, coeff_C_mul, coeff_euler, coeff_deckStep, coeff_dz, Pi.sub_apply,
    Pi.mul_apply, Pi.natCast_apply]
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-(kappa * d.n * j) * (d.τ / 2 + w)))
      (Complex.exp (-(kappa * d.n * j) * (d.τ / 2 + z)) * (-(kappa * d.n * j))) z := by
    simpa only [mul_one, id_eq] using
      ((((hasDerivAt_id z).const_add (d.τ / 2)).const_mul (-(kappa * d.n * j))).cexp)
  have h2 : HasDerivAt (fun w ↦ coeff j F (w + d.τ)) (deriv (coeff j F) (z + d.τ)) z := by
    simpa only [mul_one, id_eq, Function.comp_def] using
      ((hF j (z + d.τ)).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const d.τ))
  rw [(h1.fun_mul h2).deriv]
  ring

/-- The derivative of the normal multiplier contributes the Euler shear, which cancels
between the two terms in the Poisson bracket. -/
theorem deckStep_bracket (d : Data) {F G : Series} (hF : Entire F) (hG : Entire G) :
    deckPull d (0, 1) (bracket F G) = bracket (deckPull d (0, 1) F) (deckPull d (0, 1) G) := by
  simp only [bracket, deck_mul, deckPull_sub, deckPull_C_const, dz_deckStep d hF,
    dz_deckStep d hG, deckPull_euler]
  ring

theorem entire_bracket {F G : Series} (hF : Entire F) (hG : Entire G) :
    Entire (bracket F G) := by
  let f : entireSeries := ⟨F, hF⟩
  let g : entireSeries := ⟨G, hG⟩
  rw [← poissonBracket_apply f g]
  exact (poissonBracket f g).property

private theorem bracket_add_left {F G H : Series} (hF : Entire F) (hG : Entire G) (hH : Entire H) :
    bracket (F + G) H = bracket F H + bracket G H := by
  let f : entireSeries := ⟨F, hF⟩
  let g : entireSeries := ⟨G, hG⟩
  let h : entireSeries := ⟨H, hH⟩
  rw [show bracket (F + G) H = (poissonBracket (f + g) h).val by rw [poissonBracket_apply]; rfl,
    map_add, LinearMap.add_apply, Subalgebra.coe_add, poissonBracket_apply, poissonBracket_apply]

private theorem bracket_sub_left {F G H : Series} (hF : Entire F) (hG : Entire G) (hH : Entire H) :
    bracket (F - G) H = bracket F H - bracket G H := by
  let f : entireSeries := ⟨F, hF⟩
  let g : entireSeries := ⟨G, hG⟩
  let h : entireSeries := ⟨H, hH⟩
  rw [show bracket (F - G) H = (poissonBracket (f - g) h).val by rw [poissonBracket_apply]; rfl,
    map_sub, LinearMap.sub_apply, Subalgebra.coe_sub, poissonBracket_apply, poissonBracket_apply]

private theorem bracket_neg_left {F G : Series} (hF : Entire F) (hG : Entire G) :
    bracket (-F) G = -bracket F G := by
  let f : entireSeries := ⟨F, hF⟩
  let g : entireSeries := ⟨G, hG⟩
  rw [show bracket (-F) G = (poissonBracket (-f) g).val by rw [poissonBracket_apply]; rfl,
    map_neg, LinearMap.neg_apply, Subalgebra.coe_neg, poissonBracket_apply]

private theorem bracket_sub_right {H F G : Series} (hH : Entire H) (hF : Entire F) (hG : Entire G) :
    bracket H (F - G) = bracket H F - bracket H G := by
  rw [bracket_antisymm H (F - G), bracket_sub_left hF hG hH,
    bracket_antisymm F H, bracket_antisymm G H]
  abel

private theorem eqBelow_sub_iff {k : ℕ} {F G : Series} : EqBelow k (F - G) 0 ↔ EqBelow k F G := by
  simp only [EqBelow, map_sub, map_zero, sub_eq_zero]

private theorem eqBelow_neg {k : ℕ} {F : Series} (h : EqBelow k F 0) : EqBelow k (-F) 0 := by
  intro j hj
  rw [map_neg, h j hj, map_zero, neg_zero]

private theorem eqBelow_sub {k : ℕ} {F F' G G' : Series} (hf : EqBelow k F F') (hg : EqBelow k G G') :
    EqBelow k (F - G) (F' - G') := by
  intro j hj
  rw [map_sub, map_sub, hf j hj, hg j hj]

theorem bracket_right_raises_congruence {m k : ℕ} {H F G : Series}
    (hH : Entire H) (hF : Entire F) (hG : Entire G)
    (hH₀ : EqBelow m H 0) (h : EqBelow k F G) :
    EqBelow (m + k) (bracket H F) (bracket H G) :=
  eqBelow_sub_iff.mp (bracket_sub_right hH hF hG ▸ bracket_order hH₀ (eqBelow_sub_iff.mpr h))

private theorem deckStep_order (d : Data) {k : ℕ} {F : Series} (hF : EqBelow k F 0) :
    EqBelow k (deckPull d (0, 1) F) 0 :=
  deckPull_zero d (0, 1) ▸ hF.deckPull d (0, 1)

/-- In relative degree `m`, conjugating by `flow K` changes the Hamiltonian error
from `R` to `R + K - G₀ K`. The two hypotheses on `G` describe its leading deck action
and its action on the current truncation. -/
theorem normalize_step (d : Data) {G : Series → Series} {R K F T : Series} {m k : ℕ}
    (hm : 0 < m) (hK : Entire K) (hF : Entire F) (hR : Entire R)
    (hK₀ : EqBelow m K 0) (hF₀ : EqBelow k F 0)
    (hG_entire : ∀ A, Entire A → Entire (G A))
    (hG_sub : ∀ A B, Entire A → Entire B → G (A - B) = G A - G B)
    (hG_congr : ∀ n A B, Entire A → Entire B → EqBelow n A B → EqBelow n (G A) (G B))
    (hG_first : ∀ n A, Entire A → EqBelow n A 0 → EqBelow (n + 1) (G A) (deckPull d (0, 1) A))
    (hG_error : EqBelow (m + k + 1) (G F) (T + bracket R (deckPull d (0, 1) F))) :
    EqBelow (m + k + 1) (flow K (G (flow (-K) F)))
      (T + bracket (R + K - deckPull d (0, 1) K) (deckPull d (0, 1) F)) := by
  let E := flow (-K) F
  let D := deckPull d (0, 1)
  let B := bracket K F
  have hB : Entire B := entire_bracket hK hF
  have hB₀ : EqBelow (m + k) B 0 := bracket_order hK₀ hF₀
  have hE : Entire E := entire_flow hK.neg hF (eqBelow_neg (hK₀.mono hm))
  have hE₀ : EqBelow k E 0 := flow_preserves_order (eqBelow_neg hK₀) hF₀
  have hEt : EqBelow (m + k + 1) E (F - B) := by
    simpa only [bracket_neg_left hK hF, sub_eq_add_neg, E, B] using
      flow_leading hm (eqBelow_neg hK₀) hF₀
  have hEF : EqBelow (k + 1) E F := by
    have ht := eqBelow_sub (EqBelow.refl F) (hB₀.mono (show k + 1 ≤ m + k by omega))
    exact (hEt.mono (by omega)).trans (by simpa only [sub_zero] using ht)
  have hGE : EqBelow (k + 1) (G E) (D F) :=
    (hG_first k E hE hE₀).trans (hEF.deckPull d (0, 1))
  have hGE₀ : EqBelow k (G E) 0 := (hGE.mono (by omega)).trans (deckStep_order d hF₀)
  have hGB := hG_first (m + k) B hB hB₀
  have hGD : EqBelow (m + k + 1) (G E) (T + bracket R (D F) - D B) := by
    have hFB : Entire (F - B) := by simpa only [sub_eq_add_neg] using hF.add hB.neg
    refine (hG_congr _ _ _ hE hFB hEt).trans ?_
    rw [hG_sub F B hF hB]
    exact eqBelow_sub hG_error hGB
  have hBK : EqBelow (m + k + 1) (bracket K (G E)) (bracket K (D F)) := by
    simpa only [Nat.add_assoc] using
      bracket_right_raises_congruence hK (hG_entire E hE) (entire_deckStep d hF) hK₀ hGE
  have hcorr := (flow_leading hm hK₀ hGE₀).trans (hGD.add hBK)
  change EqBelow (m + k + 1) (flow K (G E)) (T + bracket (R + K - D K) (D F))
  rw [bracket_sub_left (hR.add hK) (entire_deckStep d hK) (entire_deckStep d hF),
    bracket_add_left hR hK (entire_deckStep d hF)]
  have heq : D B = bracket (D K) (D F) := deckStep_bracket d hK hF
  rw [heq] at hcorr
  convert hcorr using 1
  abel

/-- The degree-`m` series with the prescribed Laurent coefficient on the covering plane. -/
@[expose] def laurentMonomial (m : ℕ) (r : ℤ → ℂ) : Series :=
  monomial m fun z ↦ laurentSum r (Complex.exp (kappa * z))

theorem entire_laurentMonomial {r : ℤ → ℂ} (hr : LaurentSummable r) (m : ℕ) :
    Entire (laurentMonomial m r) := by
  intro j z
  rw [laurentMonomial, coeff_monomial]
  split_ifs
  · have hopen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    have hnz : Complex.exp (kappa * z) ∈ ({0}ᶜ : Set ℂ) := Complex.exp_ne_zero _
    have h : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (kappa * w)) z := by fun_prop
    exact (hr.differentiableOn_sum.analyticAt (hopen.mem_nhds hnz)).comp (f := fun w ↦
      Complex.exp (kappa * w)) h
  · exact analyticAt_const

theorem order_laurentMonomial (m : ℕ) (r : ℤ → ℂ) : EqBelow m (laurentMonomial m r) 0 := by
  intro j hj
  rw [laurentMonomial, coeff_monomial, ite_eq_right hj.ne, map_zero]

/-- In the split degree, the corrected leading Hamiltonian is exactly the wall term. -/
theorem DegreeSplit.monomial_equation {d : Data} {m : ℕ} [NeZero (d.n * m)]
    (hm : 0 < m) {r : ℤ → ℂ} {cut : Fin (d.n * m) → ℤ}
    {aK : (Fin (d.n * m) → ℂ) × (ℤ → ℂ)} (hr : LaurentSummable r)
    (h : DegreeSplit (d.n * m) r (normalizingGaussian d m) cut aK) :
    laurentMonomial m r + laurentMonomial m aK.2 - deckPull d (0, 1) (laurentMonomial m aK.2) =
      laurentMonomial m (wallPart (d.n * m) (normalizingGaussian d m) cut aK.1) := by
  ext j z
  simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, coeff_deckStep, laurentMonomial,
    coeff_monomial]
  split_ifs with hj
  · subst j
    linear_combination h.function_equation hm hr z
  · simp

/-- The representative chosen by a real cutting slope, in the coordinates
`j = i + (n*m)*k` on a residue class. -/
@[expose] def slopeCut (d : Data) (m : ℕ) (μ : ℝ) (i : Fin (d.n * m)) : ℤ :=
  ⌊(μ * m - (i.val : ℝ)) / (d.n * m)⌋ + 1

theorem slopeCut_spec (d : Data) (m : ℕ) [NeZero (d.n * m)] (hm : 0 < m)
    (μ : ℝ) (i : Fin (d.n * m)) (p : ℤ) :
    p = slopeCut d m μ i ↔
      μ < (residueIndex (d.n * m) i p : ℝ) / m ∧
        (residueIndex (d.n * m) i p : ℝ) / m ≤ μ + d.n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd' : (0 : ℝ) < d.n := by exact_mod_cast d.hn
  have hD : (0 : ℝ) < d.n * m := mul_pos hd' hm'
  let t : ℝ := (μ * m - (i.val : ℝ)) / (d.n * m)
  have hl := Int.floor_le t
  have hu := Int.lt_floor_add_one t
  have hcut : (slopeCut d m μ i : ℝ) = (⌊t⌋ : ℝ) + 1 := by
    simp only [slopeCut, t, Int.cast_add, Int.cast_one]
  have hindex : (residueIndex (d.n * m) i p : ℝ) = (p : ℝ) * (d.n * m) + i.val := by
    simp only [residueIndex, Int.divModEquiv_symm_apply, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Nat.cast_mul]
  have h1 : (μ < (residueIndex (d.n * m) i p : ℝ) / m) ↔ t < p := by
    rw [hindex, lt_div_iff₀ hm']
    change μ * m < (p : ℝ) * (d.n * m) + (i.val : ℝ) ↔
      (μ * m - (i.val : ℝ)) / (d.n * m) < (p : ℝ)
    rw [div_lt_iff₀ hD]
    constructor <;> intro h <;> linarith
  have h2 : (residueIndex (d.n * m) i p : ℝ) / m ≤ μ + d.n ↔ (p : ℝ) ≤ t + 1 := by
    rw [hindex, div_le_iff₀ hm', ← sub_le_iff_le_add]
    change _ ↔ (p : ℝ) - 1 ≤ (μ * m - (i.val : ℝ)) / (d.n * m)
    rw [le_div_iff₀ hD]
    constructor <;> intro h <;> nlinarith
  rw [h1, h2]
  constructor
  · intro hp
    rw [hp, hcut]
    exact ⟨hu, by linarith⟩
  · rintro ⟨hp, hp'⟩
    have hp₁ : ⌊t⌋ < p := by exact_mod_cast (hl.trans_lt hp)
    have hp₂ : p ≤ ⌊t⌋ + 1 := by
      have hlt : (p : ℝ) < (⌊t⌋ : ℝ) + 2 := by linarith
      have hlt' : (p : ℝ) < ((⌊t⌋ + 1 + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hlt'' : p < ⌊t⌋ + 1 + 1 := by exact_mod_cast hlt'
      omega
    change p = ⌊t⌋ + 1
    omega

/-- In positive degree, the two ratios of a logarithmic vector field come from one
Hamiltonian if they satisfy the linearized Poisson identity. -/
theorem leading_hamiltonian_coordinates {m : ℕ} (hm : 0 < m) (p l : ℂ → ℂ)
    (h : ∀ z, deriv p z = -(kappa * m) * l z) :
    let R : Series := monomial m fun z ↦ p z / m
    bracket R expBase = monomial m (fun z ↦ p z * Complex.exp (kappa * z)) ∧
      bracket R X = monomial (m + 1) l := by
  have hm₀ : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  intro R
  have hexp : deriv (fun z : ℂ ↦ Complex.exp (kappa * z)) =
      fun z ↦ kappa * Complex.exp (kappa * z) := by
    funext z
    have hd : DifferentiableAt ℂ (fun w : ℂ ↦ kappa * w) z := by fun_prop
    rw [deriv_cexp hd, deriv_const_mul_field, deriv_id'', mul_one, mul_comm]
  have hdiv : deriv (fun z ↦ p z / (m : ℂ)) = fun z ↦ deriv p z / (m : ℂ) := by
    exact funext fun _ ↦ deriv_div_const _
  constructor
  · unfold expBase
    rw [← monomial_zero_eq_C_apply, bracket]
    rw [show R = monomial m (fun z ↦ p z / (m : ℂ)) by rfl, euler_monomial, euler_monomial,
      dz_monomial, dz_monomial, hexp]
    simp only [Nat.cast_zero, zero_mul, map_zero, mul_zero, sub_zero, monomial_mul_monomial,
      add_zero]
    rw [monomial_eq_C_mul_X_pow, ← mul_assoc, ← map_mul, ← monomial_eq_C_mul_X_pow]
    congr 1
    funext z
    simp only [Pi.mul_apply, Pi.natCast_apply]
    field_simp [hm₀, kappa_ne_zero]
  · rw [show (X : Series) = monomial 1 (1 : ℂ → ℂ) by simpa only [pow_one] using
      (X_pow_eq 1 (R := ℂ → ℂ))]
    rw [bracket]
    have hderiv : deriv (1 : ℂ → ℂ) = 0 := funext fun z ↦ deriv_const z 1
    rw [show R = monomial m (fun z ↦ p z / (m : ℂ)) by rfl, euler_monomial, euler_monomial,
      dz_monomial, dz_monomial, hderiv, hdiv]
    simp only [map_zero, mul_zero, Nat.cast_one, zero_sub, monomial_mul_monomial,
      ← map_neg, mul_one]
    rw [monomial_eq_C_mul_X_pow, ← mul_assoc, ← map_mul, ← monomial_eq_C_mul_X_pow]
    congr 1
    funext z
    simp only [Pi.mul_apply, Pi.neg_apply, h]
    field_simp [hm₀, kappa_ne_zero]

end EllipticNeighborhoods
