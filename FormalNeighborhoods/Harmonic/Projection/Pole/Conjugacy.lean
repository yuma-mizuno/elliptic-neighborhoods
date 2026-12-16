module

public import FormalNeighborhoods.Harmonic.Projection.Period.Variation
public import FormalNeighborhoods.Harmonic.Projection.Pole.Transport

/-! Transporting a meromorphic numerator through the conjugacy of monodromies. -/
@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Series
open scoped Topology

variable {d : Data} {b : ℝ} {m : ℕ}

/-- The normal multiplier of the second-period deck step, considered as a constant transverse
series. -/
def bareNormal (d : Data) : Series := C (d.factor (0,1))

private theorem analytic_factor_shift (d : Data) (l : ℤ × ℤ) (z : ℂ) :
    AnalyticAt ℂ (d.factor l) z := by
  unfold Data.factor
  simp_rw [TauCeti.thetaFactor_def]
  fun_prop

/-- The bare deck action on the numerator of a meromorphic series of pole bound m. -/
def poleDeck (d : Data) (m : ℕ) (F : Series) : Series :=
  PowerSeries.mk fun k z ↦ d.factor (0,1) z ^ k * (d.factor (0,1) z)⁻¹ ^ m * coeff k F (z+d.τ)

theorem entire_poleDeck (d : Data) (m : ℕ) {F : Series} (hF : Entire F) :
    Entire (poleDeck d m F) := by
  intro k z
  rw [poleDeck, coeff_mk]
  have ha := analytic_factor_shift d (0,1) z
  have hn : d.factor (0,1) z ≠ 0 := by simp [Data.factor, TauCeti.thetaFactor_def]
  exact ((ha.pow k).mul ((ha.inv hn).pow m)).mul
    ((hF k (z+d.τ)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)

theorem deck_clear (d : Data) (m : ℕ) (F : Series) :
    bareNormal d ^ m * poleDeck d m F = deckPull d (0,1) F := by
  rw [bareNormal, ← map_pow]
  ext k z
  rw [coeff_C_mul, Pi.mul_apply, Pi.pow_apply, poleDeck, deckPull, coeff_mk, coeff_mk]
  simp only [Data.shift, Int.cast_zero, add_zero, Int.cast_one, one_mul]
  have hn : d.factor (0,1) z ≠ 0 := by simp [Data.factor, TauCeti.thetaFactor_def]
  have he : d.factor (0,1) z ^ m * (d.factor (0,1) z)⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hn, one_pow]
  calc
    _ = (d.factor (0,1) z ^ m * (d.factor (0,1) z)⁻¹ ^ m) *
        (d.factor (0,1) z ^ k * coeff k F (z+d.τ)) := by ac_rfl
    _ = _ := by rw [he, one_mul]

theorem bareNormal_X (d : Data) : X * bareNormal d = deckPull d (0,1) X := by
  ext j z
  cases j with
  | zero => simp [deckPull]
  | succ k =>
    rw [coeff_succ_X_mul, deckPull, coeff_mk, coeff_X]
    by_cases h : k = 0
    · subst k
      simp [bareNormal]
    · simp [h, bareNormal, coeff_C]

theorem eqBelow_mul_unit_cancel {R F G : Series} {k : ℕ} (hR : IsUnit R)
    (he : JetEq k (R*F) (R*G)) : JetEq k F G := by
  obtain ⟨u, rfl⟩ := hR
  have hh := (JetEq.refl (↑u⁻¹ : Series)).mul he
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using hh



/-- The tail of the image of the normal generator under an algebra map. -/
def normalUnit (D : entireSeries →ₐ[ℂ] entireSeries) : entireSeries :=
  ⟨tail (D entireNormal).val, fun j z ↦ by
    rw [coeff_tail]
    exact (D entireNormal).property _ z⟩

theorem normalUnit_factor (D : entireSeries →ₐ[ℂ] entireSeries)
    (hD : coeff 0 (D entireNormal).val = 0) :
    entireNormal * normalUnit D = D entireNormal :=
  Subtype.ext (x_mul_tail_of_zero hD)

theorem normalUnit_comp (D E : entireSeries →ₐ[ℂ] entireSeries)
    (hD : coeff 0 (D entireNormal).val = 0) (hE : coeff 0 (E entireNormal).val = 0) :
    normalUnit (D.comp E) = normalUnit D * D (normalUnit E) := by
  have e : (D.comp E) entireNormal = entireNormal * (normalUnit D * D (normalUnit E)) := by
    rw [← mul_assoc,normalUnit_factor D hD,← map_mul,normalUnit_factor E hE,AlgHom.comp_apply]
  apply Subtype.ext
  ext j : 1
  change coeff j (tail ((D.comp E) entireNormal).val) = _
  rw [coeff_tail,e,Subalgebra.coe_mul]
  exact coeff_succ_X_mul _ _

/-- The image of a numerator is related to the transformed numerator by the appropriate power of the
normal factor. -/
def PreservesPole (m : ℕ) (D : entireSeries →ₐ[ℂ] entireSeries) (F G : entireSeries) : Prop :=
  normalUnit D ^ m * G = D F

theorem PreservesPole.comp {D E : entireSeries →ₐ[ℂ] entireSeries}
    {F G L : entireSeries} (hd : PreservesPole m D G L) (he : PreservesPole m E F G)
    (hD : coeff 0 (D entireNormal).val = 0) (hE : coeff 0 (E entireNormal).val = 0) :
    PreservesPole m (D.comp E) F L := by
  unfold PreservesPole at *
  rw [normalUnit_comp D E hD hE,mul_pow,mul_comm _ (_ ^ m),mul_assoc,hd,
    ← map_pow,← map_mul,he,AlgHom.comp_apply]

/-- The pole numerator associated with an algebra map of entire series. -/
def poleLift (m : ℕ) (D : entireSeries →ₐ[ℂ] entireSeries) (F : entireSeries) : entireSeries :=
  ⟨poleImage m D F,entire_poleImage m D F⟩

theorem poleLift_spec (m : ℕ) (D : entireSeries →ₐ[ℂ] entireSeries)
    (hD : coeff 1 (D entireNormal).val = 1) (F : entireSeries) :
    PreservesPole m D F (poleLift m D F) := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul,Subalgebra.coe_pow]
  exact tail_mul_poleImage _ _ _ hD

/-- The action of the second-period deck step on a pole-cleared entire numerator. -/
def poleDeckLift (d : Data) (m : ℕ) (F : entireSeries) : entireSeries :=
  ⟨poleDeck d m F.val,entire_poleDeck d m F.property⟩

theorem normalUnit_deck (d : Data) : (normalUnit (deckStepAlgHom d)).val = bareNormal d := by
  ext j : 1
  change coeff j (tail (deckPull d (0,1) X)) = _
  rw [coeff_tail,← bareNormal_X,coeff_succ_X_mul]

theorem poleDeckLift_spec (d : Data) (m : ℕ) (F : entireSeries) :
    PreservesPole m (deckStepAlgHom d) F (poleDeckLift d m F) := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul,Subalgebra.coe_pow,normalUnit_deck]
  exact deck_clear d m F.val

theorem coeff_deck_normal_zero (d : Data) : coeff 0 (deckStepAlgHom d entireNormal).val = 0 := by
  change coeff 0 (deckPull d (0,1) X) = _
  rw [← bareNormal_X]
  simp

theorem coeff_normal_of_order {D : entireSeries →ₐ[ℂ] entireSeries}
    (ho : JetEq 2 (D entireNormal).val X) :
    coeff 0 (D entireNormal).val = 0 ∧ coeff 1 (D entireNormal).val = 1 := by
  rw [ho 0 (by decide),ho 1 (by decide)]
  simp

theorem vertical_normal (hs : Irrational b) (y : ℝ) (h : Walls d) :
    coeff 0 (verticalOperator hs y h entireNormal).val = 0 ∧
    coeff 1 (verticalOperator hs y h entireNormal).val = 1 :=
  coeff_normal_of_order (verticalOperator_order hs y h 1 entireNormal
    ((eqBelow_one_iff _ _).mpr (by change coeff 0 (X : Series) = _; simp)))

theorem transport_normal (B : HamiltonPath) (a t : ℝ) :
    coeff 0 ((transportAlgEquiv B a t).toAlgHom entireNormal).val = 0 ∧
    coeff 1 ((transportAlgEquiv B a t).toAlgHom entireNormal).val = 1 := by
  apply coeff_normal_of_order
  rw [AlgEquiv.toAlgHom_apply,transportAlgEquiv_apply]
  exact transport_order B a t entireNormal (m := 1)
    ((eqBelow_one_iff _ _).mpr (by change coeff 0 (X : Series) = _; simp))

/-- The period operator on entire pole numerators, with the normal factors removed to the prescribed
order. -/
def polePeriod (b y : ℝ) (h : Walls d) (m : ℕ) (F : entireSeries) : entireSeries :=
  poleLift m (transportAlgEquiv ((gaussianRectangle d (completion_spec h)).horizontalPath y)
    (b-1) b).toAlgHom (poleDeckLift d m F)

theorem polePeriod_spec (b y : ℝ) (h : Walls d) (m : ℕ) (F : entireSeries) :
    PreservesPole m (periodOperator b y h) F (polePeriod b y h m F) :=
  (poleLift_spec _ _ (transport_normal _ _ _).2 _).comp (poleDeckLift_spec _ _ _)
    (transport_normal _ _ _).1 (coeff_deck_normal_zero d)


private theorem normalUnit_eqBelow {D E : entireSeries →ₐ[ℂ] entireSeries}
    (he : JetEq (m+2) (D entireNormal).val (E entireNormal).val) :
    JetEq (m+1) (normalUnit D).val (normalUnit E).val := by
  intro j hj
  change coeff j (tail (D entireNormal).val) = coeff j (tail (E entireNormal).val)
  rw [coeff_tail,coeff_tail,he _ (by omega)]

private theorem normalUnit_isUnit {D : entireSeries →ₐ[ℂ] entireSeries}
    (hD : IsUnit (coeff 1 (D entireNormal).val)) : IsUnit (normalUnit D).val := by
  rw [PowerSeries.isUnit_iff_constantCoeff,← coeff_zero_eq_constantCoeff_apply]
  change IsUnit (coeff 0 (tail (D entireNormal).val))
  rw [coeff_tail]
  exact hD

private theorem pole_fixed {P V S : entireSeries →ₐ[ℂ] entireSeries} {F G L : entireSeries}
    (hp : PreservesPole m P G L) (hv : PreservesPole m V F G)
    (hP : coeff 0 (P entireNormal).val = 0) (hV : coeff 0 (V entireNormal).val = 0)
    (hS : coeff 0 (S entireNormal).val = 0) (h₁ : IsUnit (coeff 1 ((P.comp V) entireNormal).val))
    (hf : FilteredOperator V)
    (he : ∀ A, JetEq (m+2) ((P.comp V) A).val ((V.comp S) A).val)
    (hs : JetEq (m+1) ((normalUnit S ^ m * F : entireSeries).val) (S F).val) :
    JetEq (m+1) L.val G.val := by
  have hL := hp.comp hv hP hV
  have hG : JetEq (m+1) ((normalUnit (V.comp S) ^ m * G : entireSeries).val)
      ((V.comp S) F).val := by
    unfold PreservesPole at hv
    rw [normalUnit_comp _ _ hV hS,mul_pow,mul_comm _ (_ ^ m),mul_assoc,hv,
      ← map_pow,← map_mul,AlgHom.comp_apply]
    exact hf hs
  have h₂ : JetEq (m+1) ((normalUnit (P.comp V) ^ m * G : entireSeries).val)
      ((normalUnit (V.comp S) ^ m * G : entireSeries).val) := by
    simp only [Subalgebra.coe_mul,Subalgebra.coe_pow]
    exact ((normalUnit_eqBelow (he entireNormal)).pow _).mul (.refl _)
  apply eqBelow_mul_unit_cancel ((normalUnit_isUnit h₁).pow m)
  simp only [← Subalgebra.coe_pow,← Subalgebra.coe_mul]
  unfold PreservesPole at hL
  rw [hL]
  exact ((he F).mono (by omega)).trans (h₂.trans hG).symm


theorem poleStandardStep_clear (h : Walls d) (ss : List ℚ) (m : ℕ) {F : Series} (eF : Entire F) :
    (hamiltonStep h ss X)^m * poleStandardStep h ss m F = X^m * hamiltonStep h ss F := by
  let S := hamiltonStepAlgHom h ss
  have hx : (hamiltonStep h ss X)^m = poleStandardStep h ss 0 (X^m) := by
    rw [show hamiltonStep h ss X = (S entireNormal).val from (hamiltonStepAlgHom_apply h ss entireNormal).symm]
    rw [← Subalgebra.coe_pow, ← map_pow, hamiltonStepAlgHom_apply, hamiltonStep_eq_standardStep]
    rfl
  have ep : Entire ((X : Series)^m) := (entireNormal ^ m : entireSeries).property
  rw [hx, ← poleStandardStep_mul h ss 0 m ep eF, zero_add]
  clear hx ep
  induction m with
  | zero => rw [pow_zero, one_mul, one_mul, hamiltonStep_eq_standardStep]; rfl
  | succ m ih =>
    rw [pow_succ', mul_assoc, poleStandardStep_x_mul, ih, mul_assoc]

theorem IsPolarClass.period_fixed {h : Walls d} {F : Series} (hs : Irrational b)
    (hF : IsPolarClass h (-b * d.n) m F) (y : ℝ) :
    let G := poleLift m (verticalOperator hs y h) ⟨F,hF.1⟩
    JetEq (m+1) (polePeriod b y h m G).val G.val := by
  obtain ⟨ss,hss⟩ := exists_isSlopeList d (-b * d.n) (m+1)
  have heq : JetEq (m+1) (poleStandardStep h ss m F) F := by
    intro i hi
    have e := hF.defect hss (by omega) i hi
    simpa only [map_sub, map_zero, sub_eq_zero] using e
  let S := hamiltonStepAlgHom h ss
  let V := verticalOperator hs y h
  let P := periodOperator b y h
  have hSA (A : entireSeries) : (S A).val = hamiltonStep h ss A.val := hamiltonStepAlgHom_apply _ _ _
  have hS : coeff 0 (S entireNormal).val = 0 := by
    funext z
    rw [hSA]
    change coeff 0 (hamiltonStep h ss X) z = _
    simp [coeff_zero_hamiltonStep]
  have hP : coeff 0 (P entireNormal).val = 0 := by
    rw [show P = periodOperator b y h from rfl,periodOperator_apply]
    rw [transport_order _ _ _ _ (eqBelow_zero _ _) 0 (by decide)]
    exact coeff_deck_normal_zero d
  have he (A) : JetEq (m+2) ((P.comp V) A).val ((V.comp S) A).val :=
    (period_conjugacy hs y h hss A).mono (by omega)
  have h₁ : IsUnit (coeff 1 ((P.comp V) entireNormal).val) := by
    rw [he _ 1 (by omega),AlgHom.comp_apply,
      verticalOperator_order hs y h 1 (S entireNormal)
        ((eqBelow_one_iff _ _).mpr (by rw [hS,map_zero])) 1 (by decide)]
    rw [hSA]
    change IsUnit (coeff 1 (hamiltonStep h ss X))
    rw [show coeff 1 (hamiltonStep h ss X) = d.factor (0,1) from funext (hamiltonStep_X_one h ss)]
    refine ⟨⟨d.factor (0,1), fun z ↦ (d.factor (0,1) z)⁻¹, ?_, ?_⟩, rfl⟩
    · funext z
      exact mul_inv_cancel₀ (by simp [factor_step])
    · funext z
      exact inv_mul_cancel₀ (by simp [factor_step])
  refine pole_fixed (P := P) (V := V) (S := S)
    (polePeriod_spec b y h m _) (poleLift_spec _ _ (vertical_normal hs y h).2 _)
    hP (vertical_normal hs y h).1 hS h₁
    (filteredOperator_of_order _ (verticalOperator_order hs y h)) he ?_
  intro j hj

  have eX : X * (normalUnit S).val = hamiltonStep h ss X :=
    (x_mul_tail_of_zero hS).trans (hSA _)
  have e := poleStandardStep_clear h ss m hF.1
  rw [← eX, mul_pow, mul_assoc] at e
  have he' := congrArg (coeff (j+m)) e
  rw [coeff_X_pow_mul, coeff_X_pow_mul] at he'
  rw [Subalgebra.coe_mul,Subalgebra.coe_pow,hSA]
  exact ((JetEq.refl _).mul heq.symm _ hj).trans he'

end FormalNeighborhoods
