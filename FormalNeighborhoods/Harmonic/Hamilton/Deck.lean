module

public import FormalNeighborhoods.Harmonic.Hamilton.Gaussian.Rectangle
public import FormalNeighborhoods.Harmonic.Walls.Step

/-! Equivariance of the strict coordinate and of Hamiltonian transport under the deck period. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries

private theorem factor_fieldFactor (d : Data) (m : ℕ) (z : ℂ) :
    d.factor (0,1) z ^ m = fieldFactor d m (exponentialBase z) := by
  rw [factor_step, ← Complex.exp_mul_natCast, fieldFactor, exponentialBase, ← Complex.exp_intCast_mul,
    ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem exponentialBase_add_period (d : Data) (z : ℂ) :
    exponentialBase (z + d.τ) = Complex.exp (kappa * d.τ) * exponentialBase z := by
  unfold exponentialBase
  rw [mul_add, Complex.exp_add, mul_comm]

theorem rescale_C (a c : ℂ) : rescale a (C c) = C c := by
  ext m
  rw [coeff_rescale]
  cases m <;> simp [coeff_C]

theorem rescale_exponentialCoordinate {L K : ℂ⟦X⟧}
    (hL : constantCoeff L = 0) (hK : constantCoeff K = 0) {a : ℂ} (ha : a ≠ 0)
    (h : rescale a L = K) :
    a⁻¹ • rescale a (exponentialCoordinate L hL).toPowerSeries =
      (exponentialCoordinate K hK).toPowerSeries := by
  change a⁻¹ • rescale a (X * seriesExp L) = X * seriesExp K
  rw [map_mul, rescale_X, seriesExp, rescale_subst (.of_constantCoeff_zero' hL), h]
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply, ← mul_assoc, ← mul_assoc, ← map_mul,
    Algebra.algebraMap_self, RingHom.id_apply, inv_mul_cancel₀ ha, map_one, one_mul]
  rfl

private theorem rescale_inverse_exponentialCoordinate {L K : ℂ⟦X⟧}
    (hL : constantCoeff L = 0) (hK : constantCoeff K = 0) {a : ℂ} (ha : a ≠ 0)
    (h : rescale a L = K) (F : ℂ⟦X⟧) :
    rescale a ((exponentialCoordinate L hL).substAlgEquiv.symm F) =
      (exponentialCoordinate K hK).substAlgEquiv.symm (rescale a F) := by
  apply (exponentialCoordinate K hK).substAlgEquiv.injective
  rw [AlgEquiv.apply_symm_apply, TauCeti.FormalCoordinate.substAlgEquiv_apply]
  have he := rescale_subst_eq_subst_inv_smul_rescale
    (exponentialCoordinate L hL).constantCoeff_toPowerSeries a
    ((exponentialCoordinate L hL).substAlgEquiv.symm F)
  rw [rescale_exponentialCoordinate hL hK ha h, ← TauCeti.FormalCoordinate.substAlgEquiv_apply,
    AlgEquiv.apply_symm_apply] at he
  exact he.symm

theorem rescale_fields (d : Data) (ξ : Walls d) (s : ℝ) (u z : ℂ) :
    let a := d.factor (0,1) z
    let x := exponentialBase z
    let y := exponentialBase (z + d.τ)
    rescale a (fieldA d ξ (s + 1) u y) = fieldA d ξ s u x ∧
    rescale a (fieldU d ξ (s + 1) u y) = fieldU d ξ s u x := by
  intro a x y
  constructor
  · ext m
    rw [coeff_rescale]
    change d.factor (0,1) z ^ m * coeff m (fieldA d ξ (s + 1) u (exponentialBase (z+d.τ))) =
      coeff m (fieldA d ξ s u (exponentialBase z))
    rw [factor_fieldFactor, exponentialBase_add_period]
    exact (fields_deck d ξ m s u (exponentialBase_ne_zero z)).1
  · ext m
    rw [coeff_rescale]
    change d.factor (0,1) z ^ m * coeff m (fieldU d ξ (s + 1) u (exponentialBase (z+d.τ))) =
      coeff m (fieldU d ξ s u (exponentialBase z))
    rw [factor_fieldFactor, exponentialBase_add_period]
    exact (fields_deck d ξ m s u (exponentialBase_ne_zero z)).2

/-- The strict normal coordinate preserves the deck law of the unprimed fields. -/
theorem rescale_primedFields (d : Data) (ξ : Walls d) (s : ℝ) (u z : ℂ) :
    let a := d.factor (0,1) z
    let x := exponentialBase z
    let y := exponentialBase (z + d.τ)
    rescale a (primedFieldA d ξ (s + 1) u y) = primedFieldA d ξ s u x ∧
    rescale a (primedFieldU d ξ (s + 1) u y) = primedFieldU d ξ s u x := by
  intro a x y
  have ha : a ≠ 0 := by
    change d.factor (0,1) z ≠ 0
    rw [factor_step]
    exact Complex.exp_ne_zero _
  have ⟨hA,hU⟩ := rescale_fields d ξ s u z
  change rescale a (fieldA d ξ (s + 1) u y) = fieldA d ξ s u x at hA
  change rescale a (fieldU d ξ (s + 1) u y) = fieldU d ξ s u x at hU
  have hh : rescale a (transverseLog d ξ (s + 1) u y) = transverseLog d ξ s u x := by
    simp only [transverseLog, map_mul, rescale_C, hA]
  have hc := rescale_inverse_exponentialCoordinate
    (constantCoeff_transverseLog d ξ (s + 1) u y) (constantCoeff_transverseLog d ξ s u x) ha hh
  constructor
  · unfold primedFieldA fieldCoordinate
    rw [hc, hA]
  · unfold primedFieldU fieldCoordinate
    rw [hc, hU]

theorem deck_rectangleA (d : Data) (H : ℂ → Walls d) (s t : ℝ) :
    deckPull d (0,1) (rectangleA d H (s + 1,t)) = rectangleA d H (s,t) := by
  ext m z
  simp only [coeff_deckStep, coeff_rectangleA]
  have he := congrArg (coeff m) (rescale_primedFields d (H (logVerticalParameter d t)) s
    (logVerticalParameter d t) z).1
  simpa only [coeff_rescale] using he

theorem deck_rectangleU (d : Data) (H : ℂ → Walls d) (s t : ℝ) :
    deckPull d (0,1) (rectangleU d H (s + 1,t)) = rectangleU d H (s,t) := by
  ext m z
  simp only [coeff_deckStep, coeff_rectangleU]
  have he := congrArg (coeff m) (rescale_primedFields d (H (logVerticalParameter d t)) s
    (logVerticalParameter d t) z).2
  simpa only [coeff_rescale] using he

theorem deck_gaussianHorizontal (d : Data) (H : ℂ → Walls d) (s t : ℝ) :
    deckPull d (0,1) (gaussianHorizontal d H (s + 1,t)) = gaussianHorizontal d H (s,t) := by
  simp only [gaussianHorizontal, deck_mul, deckPull_C_const, deck_rectangleA]

theorem deck_gaussianVertical (d : Data) (H : ℂ → Walls d) (s t : ℝ) :
    deckPull d (0,1) (gaussianVertical d H (s + 1,t)) = gaussianVertical d H (s,t) := by
  simp only [gaussianVertical, deck_mul, deckPull_C_const, deck_rectangleU]

/-- Pulling a translated Hamiltonian path back by the deck period intertwines the transports. -/
theorem transport_deckStep (d : Data) (A B : HamiltonPath) (a b δ : ℝ)
    (hB : ∀ t, deckPull d (0,1) (B.field (t+δ)) = A.field t) (F : entireSeries) :
    deckStepAlgHom d (transport B (a+δ) (b+δ) F) =
      transport A a b (deckStepAlgHom d F) := by
  let G := fun t ↦ transport B (a+δ) (t+δ) F
  have hg : SolvesTransport A a (deckStepAlgHom d F).val
      (fun t ↦ (deckStepAlgHom d (G t)).val) := by
    refine ⟨?_, fun m t z ↦ ?_⟩
    · simp [G, transport_refl]
    · change HasDerivAt (fun r : ℝ ↦ coeff m (deckPull d (0,1) (G r).val) z)
        (coeff m (bracket (A.field t) (deckPull d (0,1) (G t).val)) z) t
      rw [← hB t, ← deckStep_bracket d (B.entire (t+δ)) (G t).property]
      simp only [coeff_deckStep]
      have h := (transport_solves B (a+δ) F).equation m (t+δ) (z+d.τ)
      have hc := h.scomp t ((hasDerivAt_id t).add_const δ)
      simpa only [Function.comp_def, id_eq, one_smul, G] using hc.const_mul ((d.factor (0,1) z) ^ m)
  exact Subtype.ext (congrFun (transport_unique hg (transport_solves A a (deckStepAlgHom d F))) b)

/-- Vertical transport commutes with the deck pullback when its center is shifted by one. -/
theorem gaussianVertical_transport_deckStep (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (s t₁ t₂ : ℝ) (F : entireSeries) :
    deckStepAlgHom d (transport ((gaussianRectangle d hH).verticalPath (s+1)) t₁ t₂ F) =
      transport ((gaussianRectangle d hH).verticalPath s) t₁ t₂ (deckStepAlgHom d F) := by
  simpa only [add_zero] using transport_deckStep d
    ((gaussianRectangle d hH).verticalPath s) ((gaussianRectangle d hH).verticalPath (s+1)) t₁ t₂ 0
    (fun t ↦ by
      rw [add_zero]
      exact deck_gaussianVertical d H s t) F

/-- The finite-depth period operator on the additive cover. -/
def gaussianPeriod (d : Data) {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H) (s t : ℝ)
    (F : entireSeries) : entireSeries :=
  transport ((gaussianRectangle d hH).horizontalPath t) s (s+1) (deckStepAlgHom d F)

/-- Vertical transport intertwines the period operators at its endpoints. -/
theorem period_intertwine (d : Data) {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    (s t₁ t₂ : ℝ) (F : entireSeries) :
    gaussianPeriod d hH s t₂ (transport ((gaussianRectangle d hH).verticalPath (s+1)) t₁ t₂ F) =
      transport ((gaussianRectangle d hH).verticalPath (s+1)) t₁ t₂ (gaussianPeriod d hH s t₁ F) := by
  unfold gaussianPeriod
  rw [gaussianVertical_transport_deckStep d hH s t₁ t₂]
  exact (rectangle (gaussianRectangle d hH) s t₁ (s+1) t₂ (deckStepAlgHom d F)).symm

end FormalNeighborhoods
