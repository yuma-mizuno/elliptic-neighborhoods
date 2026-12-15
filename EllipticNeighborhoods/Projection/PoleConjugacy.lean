module

public import EllipticNeighborhoods.Projection.PeriodVariation
public import EllipticNeighborhoods.Projection.WallMonodromy
public import EllipticNeighborhoods.Projection.PoleTransport

/-! Transporting a meromorphic numerator through the conjugacy of monodromies. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology

variable {d : Data} {b : ℝ} {m : ℕ}


def normalUnit (D : entireSeries →ₐ[ℂ] entireSeries) : entireSeries :=
  ⟨tail (D entireNormal).val, fun j z ↦ by
    rw [coeff_tail]
    exact (D entireNormal).property _ z⟩

theorem normalUnit_factor (D : entireSeries →ₐ[ℂ] entireSeries)
    (hD : coeff 0 (D entireNormal).val = 0) :
    entireNormal * normalUnit D = D entireNormal :=
  Subtype.ext (normal_tail_eq hD)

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

def PreservesPole (m : ℕ) (D : entireSeries →ₐ[ℂ] entireSeries) (F G : entireSeries) : Prop :=
  normalUnit D ^ m * G = D F

theorem PreservesPole.comp {D E : entireSeries →ₐ[ℂ] entireSeries}
    {F G L : entireSeries} (hd : PreservesPole m D G L) (he : PreservesPole m E F G)
    (hD : coeff 0 (D entireNormal).val = 0) (hE : coeff 0 (E entireNormal).val = 0) :
    PreservesPole m (D.comp E) F L := by
  unfold PreservesPole at *
  rw [normalUnit_comp D E hD hE,mul_pow,mul_comm _ (_ ^ m),mul_assoc,hd,
    ← map_pow,← map_mul,he,AlgHom.comp_apply]

def poleLift (m : ℕ) (D : entireSeries →ₐ[ℂ] entireSeries) (F : entireSeries) : entireSeries :=
  ⟨poleImage m D F,entire_poleImage m D F⟩

theorem poleLift_spec (m : ℕ) (D : entireSeries →ₐ[ℂ] entireSeries)
    (hD : coeff 1 (D entireNormal).val = 1) (F : entireSeries) :
    PreservesPole m D F (poleLift m D F) := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul,Subalgebra.coe_pow]
  exact tail_mul_poleImage _ _ _ hD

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
    (ho : EqBelow 2 (D entireNormal).val X) :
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

def polePeriod (b y : ℝ) (h : Walls d) (m : ℕ) (F : entireSeries) : entireSeries :=
  poleLift m (transportAlgEquiv ((gaussianRectangle d (completion_spec h)).horizontalPath y)
    (b-1) b).toAlgHom (poleDeckLift d m F)

theorem polePeriod_spec (b y : ℝ) (h : Walls d) (m : ℕ) (F : entireSeries) :
    PreservesPole m (periodOperator b y h) F (polePeriod b y h m F) :=
  (poleLift_spec _ _ (transport_normal _ _ _).2 _).comp (poleDeckLift_spec _ _ _)
    (transport_normal _ _ _).1 (coeff_deck_normal_zero d)


private theorem normalUnit_eqBelow {D E : entireSeries →ₐ[ℂ] entireSeries}
    (he : EqBelow (m+2) (D entireNormal).val (E entireNormal).val) :
    EqBelow (m+1) (normalUnit D).val (normalUnit E).val := by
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
    (he : ∀ A, EqBelow (m+2) ((P.comp V) A).val ((V.comp S) A).val)
    (hs : EqBelow (m+1) ((normalUnit S ^ m * F : entireSeries).val) (S F).val) :
    EqBelow (m+1) L.val G.val := by
  have hL := hp.comp hv hP hV
  have hG : EqBelow (m+1) ((normalUnit (V.comp S) ^ m * G : entireSeries).val)
      ((V.comp S) F).val := by
    unfold PreservesPole at hv
    rw [normalUnit_comp _ _ hV hS,mul_pow,mul_comm _ (_ ^ m),mul_assoc,hv,
      ← map_pow,← map_mul,AlgHom.comp_apply]
    exact hf hs
  have h₂ : EqBelow (m+1) ((normalUnit (P.comp V) ^ m * G : entireSeries).val)
      ((normalUnit (V.comp S) ^ m * G : entireSeries).val) := by
    simp only [Subalgebra.coe_mul,Subalgebra.coe_pow]
    exact ((normalUnit_eqBelow (he entireNormal)).pow _).mul (.refl _)
  apply eqBelow_mul_unit_cancel ((normalUnit_isUnit h₁).pow m)
  simp only [← Subalgebra.coe_pow,← Subalgebra.coe_mul]
  unfold PreservesPole at hL
  rw [hL]
  exact ((he F).mono (by omega)).trans (h₂.trans hG).symm

theorem StandardExpansion.period_fixed {g : BoundaryGerm d} {Ω : Volume g.S}
    {h : Walls d} {F : Series} {a : Am g.S m} (hΩ : Normalized g Ω) (hs : Irrational b)
    (hF : StandardExpansion g Ω h (-b * d.n) a F) (y : ℝ) :
    let G := poleLift m (verticalOperator hs y h) ⟨onLog F,entire_onLog hF.1⟩
    EqBelow (m+1) (polePeriod b y h m G).val G.val := by
  obtain ⟨ss,hss,hstep⟩ := expansion_clear_monodromy hΩ hF (2*m+1)
  let S := standardStepAlgHom h ss
  let V := verticalOperator hs y h
  let P := periodOperator b y h
  have hSA (A : entireSeries) : (S A).val = standardStep h ss A.val := standardStepAlgHom_apply _ _ _
  have hS : coeff 0 (S entireNormal).val = 0 := by
    funext z
    rw [hSA]
    change coeff 0 (standardStep h ss X) z = _
    simp [coeff_zero_standardStep]
  have hP : coeff 0 (P entireNormal).val = 0 := by
    rw [show P = periodOperator b y h from rfl,periodOperator_apply]
    rw [transport_order _ _ _ _ (eqBelow_zero _ _) 0 (by decide)]
    exact coeff_deck_normal_zero d
  have he (A) : EqBelow (m+2) ((P.comp V) A).val ((V.comp S) A).val :=
    (period_conjugacy hs y h hss A).mono (by omega)
  have h₁ : IsUnit (coeff 1 ((P.comp V) entireNormal).val) := by
    rw [he _ 1 (by omega),AlgHom.comp_apply,
      verticalOperator_order hs y h 1 (S entireNormal)
        ((eqBelow_one_iff _ _).mpr (by rw [hS,map_zero])) 1 (by decide)]
    rw [hSA]
    change IsUnit (coeff 1 (standardStep h ss X))
    rw [show coeff 1 (standardStep h ss X) = d.factor (0,1) from funext (standardStep_X_one h ss)]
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
  have e := hstep (j+m) (by omega)
  have eX : X * (normalUnit S).val = standardStep h ss X :=
    (normal_tail_eq hS).trans (hSA _)
  rw [← eX,mul_pow,mul_assoc,coeff_X_pow_mul,coeff_X_pow_mul] at e
  rw [Subalgebra.coe_mul,Subalgebra.coe_pow,hSA]
  exact e

end EllipticNeighborhoods
