module

public import EllipticNeighborhoods.Hamilton.Family

/-! Strict substitution and the two deck equations after restriction to the real surface. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Set
open scoped Topology ContDiff ComplexConjugate

variable {d : Data} {h : Walls d} {H : ℂ → Walls d} {b : ℝ} {m : ℕ}

theorem evaluateSeries_ext {F G : Series} (e : ∀ z, evaluateSeries z F = evaluateSeries z G) :
    F = G := by
  ext j z
  simpa only [coeff_evaluateSeries] using congrArg (coeff j) (e z)

def strictEvalHom (d : Data) (ξ : Walls d) (z : ℂ) : entireSeries →ₐ[ℂ] ℂ⟦X⟧ where
  toFun := strictEval d ξ z
  map_zero' := by simp [strictEval,-TauCeti.FormalCoordinate.substAlgEquiv_apply]
  map_one' := by simp [strictEval,-TauCeti.FormalCoordinate.substAlgEquiv_apply]
  map_add' _ _ := by simp [strictEval,-TauCeti.FormalCoordinate.substAlgEquiv_apply]
  map_mul' _ _ := by simp [strictEval,-TauCeti.FormalCoordinate.substAlgEquiv_apply]
  commutes' c := by
    rw [strictEval,Subalgebra.coe_algebraMap,PowerSeries.algebraMap_apply]
    change (fieldCoordinate _ _ _ _ _).substAlgEquiv (evaluateSeries z (C (fun _ ↦ c))) = _
    rw [evaluateSeries_C]
    exact AlgEquiv.commutes _ c

theorem strictEval_zero (d : Data) (ξ : Walls d) (z : ℂ) (F : entireSeries) :
    coeff 0 (strictEval d ξ z F) = coeff 0 F.val z := by
  rw [strictEval,TauCeti.FormalCoordinate.substAlgEquiv_apply,
    coeff_subst_eq_sum_range _ (TauCeti.FormalCoordinate.constantCoeff_toPowerSeries _) 0]
  simp [coeff_evaluateSeries]

theorem strictEval_one (d : Data) (ξ : Walls d) (z : ℂ) (F : entireSeries) :
    coeff 1 (strictEval d ξ z F) = coeff 1 F.val z := by
  rw [strictEval,TauCeti.FormalCoordinate.substAlgEquiv_apply,
    coeff_one_subst (TauCeti.FormalCoordinate.constantCoeff_toPowerSeries _),
    coeff_evaluateSeries,Algebra.algebraMap_self,RingHom.id_apply]
  change _ * coeff (0+1) (X * seriesExp (transverseLog _ _ _ _ _)) = _
  rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff,constantCoeff_seriesExp
    (constantCoeff_transverseLog _ _ _ _ _),mul_one]

theorem EqBelow.strictEval {F G : entireSeries} (e : EqBelow m F.val G.val)
    (d : Data) (ξ : Walls d) (z : ℂ) :
    EqBelow m (EllipticNeighborhoods.strictEval d ξ z F) (EllipticNeighborhoods.strictEval d ξ z G) := by
  intro j hj
  simp only [EllipticNeighborhoods.strictEval,TauCeti.FormalCoordinate.substAlgEquiv_apply,
    coeff_subst_eq_sum_range _ (TauCeti.FormalCoordinate.constantCoeff_toPowerSeries _) j]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [coeff_evaluateSeries,coeff_evaluateSeries,e k (by omega)]

variable (hH : IsCompletion h H) (hs : Irrational b)

def strictTransport (hH : IsCompletion h H) (hs : Irrational b) : entireSeries →ₐ[ℂ] Series where
  toFun F := strictRead d (H (conj d.τ)) (fun s ↦ standardTransport hH hs (realDepth d) s F)
  map_zero' := by
    apply evaluateSeries_ext
    intro z
    simp [evaluateSeries_strictRead,strictEval,-TauCeti.FormalCoordinate.substAlgEquiv_apply]
  map_one' := by
    apply evaluateSeries_ext
    intro z
    simp [evaluateSeries_strictRead,strictEval,-TauCeti.FormalCoordinate.substAlgEquiv_apply]
  map_add' _ _ := by
    apply evaluateSeries_ext
    intro z
    simp [evaluateSeries_strictRead,strictEval,-TauCeti.FormalCoordinate.substAlgEquiv_apply]
  map_mul' _ _ := by
    apply evaluateSeries_ext
    intro z
    simp [evaluateSeries_strictRead,strictEval,-TauCeti.FormalCoordinate.substAlgEquiv_apply]
  commutes' c := by
    apply evaluateSeries_ext
    intro z
    rw [evaluateSeries_strictRead,AlgHom.commutes]
    exact (strictEvalHom d (H (conj d.τ)) z).commutes c |>.trans
      (by rw [PowerSeries.algebraMap_apply (R := ℂ) (A := ℂ → ℂ)]; exact (evaluateSeries_C z (fun _ ↦ c)).symm)

theorem strictTransport_eval (F : entireSeries) (z : ℂ) :
    evaluateSeries z (strictTransport hH hs F) =
      strictEval d (H (conj d.τ)) z (standardTransport hH hs (realDepth d) (d.s z) F) :=
  evaluateSeries_strictRead d _ (fun s ↦ standardTransport hH hs (realDepth d) s F) z

theorem strictTransport_zero (F : entireSeries) :
    coeff 0 (strictTransport hH hs F) = coeff 0 F.val := by
  funext z
  rw [← coeff_evaluateSeries,strictTransport_eval,strictEval_zero]
  exact congrFun (standardTransport_order hH hs _ _ F (eqBelow_zero _ _) 0 (by decide)) z

theorem strictTransport_one (F : entireSeries) (hf : EqBelow 1 F.val 0) :
    coeff 1 (strictTransport hH hs F) = coeff 1 F.val := by
  funext z
  rw [← coeff_evaluateSeries,strictTransport_eval,strictEval_one]
  exact congrFun (standardTransport_order hH hs _ _ F hf 1 (by decide)) z

theorem strictTransport_pull (F : entireSeries) :
    strictTransport hH hs F =
      Series.pull (strictTransport hH hs entireBase) (strictTransport hH hs entireNormal) F.val :=
  seriesAlgHom_substitution _ (by rw [strictTransport_zero,entireNormal,coeff_zero_X]) F

theorem Data.s_add_period (d : Data) (z : ℂ) : d.s (z+d.τ) = d.s z + 1 := by
  rw [Data.s,Complex.add_im,add_div,div_self d.hτ.ne']
  rfl

theorem strictEval_deck (d : Data) (ξ : Walls d) (z : ℂ) (F : entireSeries) :
    rescale (d.factor (0,1) z) (strictEval d ξ (z+d.τ) F) =
      strictEval d ξ z (deckStepAlgHom d F) := by
  let a := d.factor (0,1) z
  have ha : a ≠ 0 := by unfold a; rw [factor_step]; exact Complex.exp_ne_zero _
  have hE : evaluateSeries z (deckStepAlgHom d F).val =
      rescale a (evaluateSeries (z+d.τ) F.val) := by
    ext j
    rw [coeff_evaluateSeries,coeff_rescale,coeff_evaluateSeries]
    exact coeff_deckStep _ _ _ _
  have hL : rescale a (transverseLog d ξ (d.s z + 1) (conj d.τ) (exponentialBase (z+d.τ))) =
      transverseLog d ξ (d.s z) (conj d.τ) (exponentialBase z) := by
    rw [transverseLog,map_mul,rescale_C]
    exact congrArg (_ * ·) (rescale_fields d ξ (d.s z) (conj d.τ) z).1
  unfold strictEval fieldCoordinate
  rw [d.s_add_period,hE,TauCeti.FormalCoordinate.substAlgEquiv_apply,
    rescale_subst_eq_subst_inv_smul_rescale
      (TauCeti.FormalCoordinate.constantCoeff_toPowerSeries _),
    rescale_exponentialCoordinate _ (constantCoeff_transverseLog _ _ _ _ _) ha hL,
    TauCeti.FormalCoordinate.substAlgEquiv_apply]

theorem strictTransport_deck {ss : List ℚ} (hss : IsSlopeList d (-b*d.n) m ss) (F : entireSeries) :
    EqBelow (m+1) (deckPull d (0,1) (strictTransport hH hs F))
      (strictTransport hH hs (standardStepAlgHom h ss F)) := by
  intro j hj
  funext z
  rw [coeff_deckStep, ← coeff_evaluateSeries, ← coeff_rescale, strictTransport_eval,
    strictEval_deck,d.s_add_period,← coeff_evaluateSeries,strictTransport_eval]
  exact ((standardTransport_deck hH hs (realDepth d) (d.s z) hss F).strictEval d
    (H (conj d.τ)) z) j hj

theorem strictTransport_int (k : ℤ) (F G : entireSeries) (he : deckPull d (k,0) F.val = G.val) :
    deckPull d (k,0) (strictTransport hH hs F) = strictTransport hH hs G := by
  ext j z
  rw [coeff_deckPull_int,← coeff_evaluateSeries,strictTransport_eval,← coeff_evaluateSeries,
    strictTransport_eval,strictEval,strictEval,
    show d.s (z+k) = d.s z by simp [Data.s],
    show exponentialBase (z+k) = exponentialBase z from exp_kappa_int_add z k]
  congr 2
  ext r
  rw [coeff_evaluateSeries,coeff_evaluateSeries,← standardTransport_int hH hs _ _ k F G he,
    coeff_deckPull_int]

theorem strictTransport_lattice {ss : List ℚ} (hss : IsSlopeList d (-b*d.n) m ss)
    (k : ℤ) (n : ℕ) (F G : entireSeries) (he : deckPull d (k,0) F.val = G.val) :
    EqBelow (m+1) (deckPull d (k,n) (strictTransport hH hs F))
      (Series.pull (strictTransport hH hs entireBase) (strictTransport hH hs entireNormal)
        ((standardStep h ss)^[n] G.val)) := by
  have hh (n : ℕ) : ((standardStepAlgHom h ss)^[n] G).val = (standardStep h ss)^[n] G.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', standardStepAlgHom_apply, ih]
  rw [← hh,← strictTransport_pull]
  induction n with
  | zero =>
    rw [Nat.cast_zero,strictTransport_int hH hs k F G he,Function.iterate_zero_apply]
    exact EqBelow.refl _
  | succ n ih =>
    rw [show (k, ((n+1 : ℕ) : ℤ)) = (0,1) + (k,(n : ℤ)) by ext <;> simp; omega,
      ← deckPull_comp, Function.iterate_succ_apply']
    exact (ih.deckPull d (0,1)).trans (strictTransport_deck hH hs hss _)

end EllipticNeighborhoods
