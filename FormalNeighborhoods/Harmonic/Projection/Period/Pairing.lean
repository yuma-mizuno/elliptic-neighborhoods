module

public import FormalNeighborhoods.Harmonic.Projection.Pole.Conjugacy
public import FormalNeighborhoods.Harmonic.Projection.Wall.Derivative
public import FormalNeighborhoods.Harmonic.Projection.Forced.Integral
public import FormalNeighborhoods.Harmonic.Projection.TranslatedMean


/-! Pairing the differentiated monodromy with a meromorphic function. -/
public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Series
open scoped Topology

variable {d : Data} {b : ℝ} {m : ℕ}


theorem transverseCT_eq_of_eqBelow {F G : Series} (h : JetEq (m+1) F G) :
    transverseCT m F = transverseCT m G := by
  unfold transverseCT
  rw [h m (Nat.lt_succ_self m)]

theorem hamVariation_eq (h ξ : Walls d) (ss : List ℚ) :
    hamVariation h ξ ss = FormalNeighborhoods.wallVariation h ξ ss := by
  apply Finset.sum_congr rfl
  intro s _
  generalize ss.filter _ = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change rayFlow h t (wallProduct h ts (wall ξ s)) = poleFlow 0 (wall h t) _
    rw [rayFlow_eq_flow, hamiltonFlow_eq_poleFlow, ih]


theorem horizontal_periodic (h : Walls d) (y s : ℝ) :
    PeriodicSeries (((gaussianRectangle d (completion_spec h)).horizontalPath y).field s) := by
  apply (PeriodicSeries.deck_iff (d := d)).mpr
  ext j z
  simp only [HamiltonRectangle.horizontalPath,gaussianRectangle,coeff_deckPull_int,
    gaussianHorizontal,coeff_C_mul,Pi.mul_apply,coeff_rectangleA,show exponentialBase (z+((1:ℤ):ℂ)) =
      exponentialBase z from exp_kappa_int_add _ _]

theorem vertical_periodic (h : Walls d) (b s : ℝ) :
    PeriodicSeries (((gaussianRectangle d (completion_spec h)).verticalPath b).field s) := by
  apply (PeriodicSeries.deck_iff (d := d)).mpr
  ext j z
  simp only [HamiltonRectangle.verticalPath,gaussianRectangle,coeff_deckPull_int,
    gaussianVertical,coeff_C_mul,Pi.mul_apply,coeff_rectangleU,show exponentialBase (z+((1:ℤ):ℂ)) =
      exponentialBase z from exp_kappa_int_add _ _]

theorem lineVariation_periodic (h ξ : Walls d) (y s : ℝ) :
    PeriodicSeries ((variationPath _ (varies_linePath h ξ y)).field s) := by
  intro j z
  change coeff j (variation (fun t ↦ (linePath h ξ y t).field s)) (z+1) =
    coeff j (variation (fun t ↦ (linePath h ξ y t).field s)) z
  simp only [coeff_variation]
  congr 1
  funext t
  exact horizontal_periodic (h+t • ξ) y s j z

theorem verticalOperator_periodic (hs : Irrational b) (y : ℝ) (h : Walls d)
    {F : entireSeries} (hf : PeriodicSeries F.val) :
    PeriodicSeries (verticalOperator hs y h F).val := by
  have e := standardTransport_int (completion_spec h) hs y b 1 F F (PeriodicSeries.deck_iff.mp hf)
  rw [standardTransport_apply,transport_refl] at e
  exact PeriodicSeries.deck_iff.mpr e

theorem verticalPole_periodic (hs : Irrational b) (y : ℝ) (h : Walls d)
    {F : entireSeries} (hf : PeriodicSeries F.val) (m : ℕ) :
    PeriodicSeries (poleLift m (verticalOperator hs y h) F).val := by
  apply periodic_poleImage
  · apply verticalOperator_periodic
    intro j z
    change coeff j (X : Series) (z+1) = coeff j (X : Series) z
    simp [coeff_X]
    split <;> rfl
  · exact verticalOperator_periodic hs y h hf

theorem poleDeck_periodic (d : Data) (m : ℕ) {F : entireSeries} (hF : PeriodicSeries F.val) :
    PeriodicSeries (poleDeckLift d m F).val := by
  have hx : deckPull d (1,0) X = X := by
    ext j z
    simp [coeff_deckPull_int,coeff_X]
    split <;> rfl
  have hb : deckPull d (1,0) (deckPull d (0,1) X) = deckPull d (0,1) X := by
    rw [deckPull_comp,add_comm,← deckPull_comp,hx]
  have hp := PeriodicSeries.deck_iff.mpr hb
  rw [← bareNormal_X] at hp
  have hfac (z : ℂ) : d.factor (0,1) (z+1) = d.factor (0,1) z := by
    simpa only [coeff_succ_X_mul,bareNormal,coeff_zero_C] using hp (0+1) z
  intro j z
  change coeff j (poleDeck d m F.val) (z+1) = coeff j (poleDeck d m F.val) z
  rw [poleDeck,coeff_mk,hfac,add_right_comm,hF j]

theorem poleLift_mul (D : entireSeries →ₐ[ℂ] entireSeries) (m : ℕ) (K F : entireSeries) :
    (poleLift m D (K*F)).val = (D K).val * (poleLift m D F).val := by
  simp only [poleLift,poleImage,map_mul,Subalgebra.coe_mul]
  ac_rfl

theorem poleDeckLift_mul (d : Data) (m : ℕ) (K F : entireSeries) :
    poleDeckLift d m (K*F) = deckStepAlgHom d K * poleDeckLift d m F := by
  have hunit : IsUnit (bareNormal d ^ m) := by
    apply IsUnit.pow
    rw [PowerSeries.isUnit_iff_constantCoeff,bareNormal,constantCoeff_C]
    refine ⟨⟨d.factor (0,1), fun z ↦ (d.factor (0,1) z)⁻¹, ?_, ?_⟩, rfl⟩
    · funext z
      exact mul_inv_cancel₀ (by simp [factor_step])
    · funext z
      exact inv_mul_cancel₀ (by simp [factor_step])
  apply Subtype.ext
  apply hunit.mul_right_inj.mp
  rw [Subalgebra.coe_mul]
  change bareNormal d ^ m * poleDeck d m (K*F).val =
    _ * (deckPull d (0,1) K.val * poleDeck d m F.val)
  rw [deck_clear,mul_left_comm,deck_clear,Subalgebra.coe_mul,deck_mul]

theorem polePeriod_mul (b y : ℝ) (h : Walls d) (m : ℕ) (K F : entireSeries) :
    (polePeriod b y h m (K*F)).val =
      (periodOperator b y h K).val * (polePeriod b y h m F).val := by
  unfold polePeriod
  rw [poleDeckLift_mul,poleLift_mul]
  rfl

theorem transverseCT_vertical (hs : Irrational b) (y : ℝ) (h : Walls d)
    {F : entireSeries} (hf : PeriodicSeries F.val) (m : ℕ) :
    transverseCT m (poleLift m (verticalOperator hs y h) F).val = transverseCT m F.val :=
  transverseCT_poleImage_vertical d (gaussian_smallTail (completion_spec h) hs) y F
    (vertical_periodic h b) hf m


theorem transverseCT_period (b y : ℝ) (h : Walls d) {F : entireSeries}
    (hf : PeriodicSeries F.val) (m : ℕ) :
    transverseCT m (polePeriod b y h m F).val = transverseCT m F.val := by
  refine (transverseCT_poleImage_transport d _ (b-1) b (poleDeckLift d m F)
    (horizontal_periodic h y) (poleDeck_periodic d m hf) m).trans ?_
  rw [transverseCT_eq_integral_add F.property hf m d.τ]
  apply intervalIntegral.integral_congr
  intro r _
  change coeff m (poleDeck d m F.val) r = _
  rw [poleDeck,coeff_mk,← mul_pow,mul_inv_cancel₀ (by simp [factor_step]),one_pow,one_mul]

theorem hamiltonStep_infinitesimal (h ξ : Walls d) (ss : List ℚ) (hs : ss.Pairwise (· < ·)) :
    Infinitesimal (fun t : ℂ ↦ hamiltonStepAlgHom (h+t • ξ) ss)
      ⟨hamVariation h ξ ss,hamVariation_entire h ξ ss⟩ := by
  intro F
  simp only [zero_smul,add_zero,poissonBracket_apply,hamiltonStepAlgHom_apply]
  exact hamiltonStep_deriv h ξ ss hs F.property

theorem hamiltonStep_varies (h ξ : Walls d) (ss : List ℚ) :
    VaryOperator (fun t : ℂ ↦ hamiltonStepAlgHom (h+t • ξ) ss) := by
  intro F
  simp only [hamiltonStepAlgHom_apply]
  exact hamiltonStep_vary h ξ ss F.property

theorem transverseCT_horizontalVariation (hs : Irrational b) (y : ℝ) (h ξ : Walls d)
    {F : entireSeries} (hf : PeriodicSeries F.val)
    {ss : List ℚ} (hss : IsSlopeList d (-b*d.n) m ss)
    (hfix : let G := poleLift m (verticalOperator hs y h) F
            JetEq (m+1) (polePeriod b y h m G).val G.val) :
    transverseCT m ((horizontalVariation b y h ξ).val * (poleLift m (verticalOperator hs y h) F).val) =
      transverseCT m (hamVariation h ξ ss * F.val) := by
  obtain ⟨K,hK,hpK,hV⟩ := vertical_infinitesimal hs y h ξ
  let W : entireSeries := ⟨hamVariation h ξ ss,hamVariation_entire h ξ ss⟩
  let G := poleLift m (verticalOperator hs y h) F
  let P := periodOperator b y h
  let V := verticalOperator hs y h
  let A := horizontalVariation b y h ξ
  have he : JetEq (m+1) (A + P K).val (K + V W).val :=
    differentiated_conjugacy hs y h ξ hss hK (hamVariation_positive h ξ ss) hV
      (hamiltonStep_infinitesimal h ξ ss hss.1) (hamiltonStep_varies h ξ ss)
  have hpG : PeriodicSeries G.val := verticalPole_periodic hs y h hf _
  have ep : transverseCT m ((P K).val * G.val) = transverseCT m (K.val * G.val) := by
    have e := transverseCT_period b y h (F := K*G) (PeriodicSeries.mul hpK hpG) m
    rw [polePeriod_mul,Subalgebra.coe_mul] at e
    exact (transverseCT_eq_of_eqBelow ((JetEq.refl (P K).val).mul
      (JetEq.symm hfix))).trans e
  have ev : transverseCT m ((V W).val * G.val) = transverseCT m (W.val * F.val) := by
    have e := transverseCT_vertical hs y h (F := W*F)
      (PeriodicSeries.mul (hamVariation_periodic h ξ ss) hf) m
    rw [poleLift_mul,Subalgebra.coe_mul] at e
    exact e
  have e := transverseCT_eq_of_eqBelow (he.mul (JetEq.refl G.val))
  rw [Subalgebra.coe_add,Subalgebra.coe_add,add_mul,add_mul,
    transverseCT_add_of_entire (A.property.mul G.property) ((P K).property.mul G.property),
    transverseCT_add_of_entire (K.property.mul G.property) ((V W).property.mul G.property),
    ep,ev,add_comm] at e
  exact add_left_cancel e



theorem transverseCT_variation_integral {h : Walls d} (hs : Irrational b) (y : ℝ)
    (ξ : Walls d) {A : Series} (ha : IsPolarClass h (-b*d.n) m A)
    {ss : List ℚ} (hss : IsSlopeList d (-b*d.n) m ss) :
    let F : entireSeries := ⟨A,ha.1⟩
    let B := (gaussianRectangle d (completion_spec h)).horizontalPath y
    let V := variationPath _ (varies_linePath h ξ y)
    (∫ s in b-1..b, transverseCT m (V.field s *
      poleImage m (transportAlgEquiv B b s).toAlgHom (poleLift m (verticalOperator hs y h) F))) =
      transverseCT m (wallVariation h ξ ss * A) := by
  intro F B V
  have hp : PeriodicSeries F.val := ha.2.1
  rw [← transverseCT_forced_integral d B V _ _ _ _ (horizontal_periodic h y)
    (lineVariation_periodic h ξ y) (verticalPole_periodic hs y h hp m), ← hamVariation_eq]
  exact transverseCT_horizontalVariation hs y h ξ hp hss (ha.period_fixed hs y)

theorem transverseCT_scalar_integral {h : Walls d} (hs : Irrational b) (y : ℝ)
    {A : Series} (ha : IsPolarClass h (-b*d.n) m A) :
    let F : entireSeries := ⟨A,ha.1⟩
    let B := (gaussianRectangle d (completion_spec h)).horizontalPath y
    (∫ s in b-1..b, transverseCT m
      (poleImage m (transportAlgEquiv B b s).toAlgHom (poleLift m (verticalOperator hs y h) F))) =
      transverseCT m A := by
  intro F B
  have hp : PeriodicSeries F.val := ha.2.1
  simp_rw [fun s ↦ transverseCT_poleImage_transport d B b s _ (horizontal_periodic h y)
    (verticalPole_periodic hs y h hp m) m,transverseCT_vertical hs y h hp m]
  rw [intervalIntegral.integral_const,show b-(b-1) = 1 by ring,one_smul]

theorem transverseCT_torus (d : Data) (m : ℕ) (b : ℝ) {F : ℝ → Series} {f : ℂ → ℂ}
    (hF : ∀ s, Entire (F s)) (hp : ∀ s, PeriodicSeries (F s))
    (hcoeff : ∀ s r : ℝ, coeff m (F s) (r + s * d.τ) = f (r + s * d.τ))
    (h₁ : Function.Periodic f 1) (hτ : Function.Periodic f d.τ) :
    (∫ s in b - 1..b, transverseCT m (F s)) = torusMean d f := by
  have e (s : ℝ) : transverseCT m (F s) = ∫ r in (0 : ℝ)..1, f (r+s*d.τ) := by
    rw [transverseCT_eq_integral_add (hF s) (hp s) _ (s*d.τ)]
    exact intervalIntegral.integral_congr fun r _ ↦ hcoeff s r
  simp_rw [e]
  simpa only [zero_add, sub_add_cancel] using
    (torusMean_eq_translated_rectangle d h₁ hτ 0 (b - 1)).symm

end FormalNeighborhoods
