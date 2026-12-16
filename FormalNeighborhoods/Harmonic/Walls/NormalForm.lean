module

public import FormalNeighborhoods.Harmonic.Analysis.Torus

public import FormalNeighborhoods.Harmonic.Formal.Raising

/-! The deck action and the leading degree of wall normalization. -/
public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries

theorem coeff_deckStep (d : Data) (F : Series) (m : ℕ) (z : ℂ) :
    coeff m (deckPull d (0, 1) F) z = d.factor (0, 1) z ^ m * coeff m F (z + d.τ) := by
  simp [deckPull, Data.shift]

theorem JetEq.deckPull {k : ℕ} {F G : Series} (h : JetEq k F G)
    (d : Data) (l : ℤ × ℤ) :
    JetEq k (FormalNeighborhoods.deckPull d l F) (FormalNeighborhoods.deckPull d l G) := by
  intro j hj
  rw [FormalNeighborhoods.deckPull, FormalNeighborhoods.deckPull, coeff_mk, coeff_mk, h j hj]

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

private theorem eqBelow_sub_iff {k : ℕ} {F G : Series} : JetEq k (F - G) 0 ↔ JetEq k F G := by
  simp only [JetEq, map_sub, map_zero, sub_eq_zero]

private theorem eqBelow_neg {k : ℕ} {F : Series} (h : JetEq k F 0) : JetEq k (-F) 0 := by
  intro j hj
  rw [map_neg, h j hj, map_zero, neg_zero]

private theorem eqBelow_sub {k : ℕ} {F F' G G' : Series} (hf : JetEq k F F') (hg : JetEq k G G') :
    JetEq k (F - G) (F' - G') := by
  intro j hj
  rw [map_sub, map_sub, hf j hj, hg j hj]

theorem bracket_right_raises_congruence {m k : ℕ} {H F G : Series}
    (hH : Entire H) (hF : Entire F) (hG : Entire G)
    (hH₀ : JetEq m H 0) (h : JetEq k F G) :
    JetEq (m + k) (bracket H F) (bracket H G) :=
  eqBelow_sub_iff.mp (bracket_sub_right hH hF hG ▸ bracket_order hH₀ (eqBelow_sub_iff.mpr h))


end FormalNeighborhoods
