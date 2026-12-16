module

public import FormalNeighborhoods.Harmonic.Projection.Numerator

/-! The leading residue of a pole numerator is periodic in the harmonic coordinate. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Series
open scoped ComplexConjugate
variable {d : Data} {h : Walls d} {b μ : ℝ} {m : ℕ}


private theorem deckPull_pow (d : Data) (l : ℤ × ℤ) (F : Series) (m : ℕ) :
    deckPull d l (F^m) = deckPull d l F ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    ext j z
    cases j <;> simp [deckPull]
  | succ m ih => rw [pow_succ, deck_mul, ih, pow_succ]

variable {F : Series} (hs : Irrational b)

theorem transport_numerator_eq (h : Walls d) (m : ℕ) (F : entireSeries) :
    tail (strictTransport (completion_spec h) hs entireNormal) ^ m *
      (transportChart h hs).numerator m F.val = strictTransport (completion_spec h) hs F := by
  rw [strictTransport_pull _ _ F]
  exact (transportChart h hs).numerator_eq m F.val

private theorem numerator_horizontal (hF : IsPolarClass h (-b*d.n) m F) :
    PeriodicSeries ((transportChart h hs).numerator m F) := by
  let s := transportChart h hs
  have he : deckPull d (1,0) s.T = s.T := strictTransport_int _ _ 1 entireNormal entireNormal
    (by change deckPull d (1,0) X = X; ext j z; simp [coeff_deckPull_int,coeff_X]; split <;> rfl)
  have ht : deckPull d (1,0) (tail s.T) = tail s.T := by
    ext j z
    rw [coeff_deckPull_int, coeff_tail, ← coeff_deckPull_int d 1 s.T, he]
  apply (PeriodicSeries.deck_iff (d := d)).mpr
  apply (s.tail_unit.pow m).mul_right_inj.mp
  conv_lhs => rw [← ht, ← deckPull_pow, ← deck_mul]
  have eq : tail s.T ^ m * (transportChart h hs).numerator m F =
      strictTransport (completion_spec h) hs ⟨F,hF.1⟩ := transport_numerator_eq hs h m ⟨F,hF.1⟩
  rw [eq]
  exact strictTransport_int _ _ _ _ _ (PeriodicSeries.deck_iff.mp hF.2.1)

private theorem numerator_vertical (hF : IsPolarClass h (-b*d.n) m F) :
    let A := (transportChart h hs).numerator m F
    JetEq (m+1) (deckPull d (0,1) A) (bareNormal d ^ m * A) := by
  intro A
  obtain ⟨ss,htt⟩ := exists_isSlopeList d (-b*d.n) (m+1)
  let D := strictTransport (completion_spec h) hs
  let s := transportChart h hs
  let S := hamiltonStepAlgHom h ss
  let f : entireSeries := ⟨F,hF.1⟩
  let U := tail s.T
  have eU : X * U = D entireNormal := x_mul_tail_of_zero s.normal_zero
  have eA : U^m * A = D f := transport_numerator_eq hs h m f
  have hS : coeff 0 (S entireNormal).val = 0 := by
    rw [hamiltonStepAlgHom_apply]
    change coeff 0 (hamiltonStep h ss X) = _
    funext z
    simp [coeff_zero_hamiltonStep]
  have en : JetEq (m+1) (bareNormal d * deckPull d (0,1) U) (U * D (normalUnit S)) := by
    have e : JetEq (m+2) (deckPull d (0,1) (D entireNormal)) (D (S entireNormal)) :=
      strictTransport_deck _ _ htt _
    rw [← eU, deck_mul, ← bareNormal_X, mul_assoc, ← normalUnit_factor S hS,
      map_mul, ← eU, mul_assoc] at e
    intro j hj
    simpa only [coeff_succ_X_mul] using e (j+1) (by omega)
  have en' : JetEq (m+1) ((normalUnit S ^ m * f : entireSeries).val) (S f).val := by
    have fix : JetEq (m+1) (poleStandardStep h ss m F) F := by
      intro i hi
      have e := hF.defect htt (by omega) i hi
      simpa only [map_sub, map_zero, sub_eq_zero] using e
    have eX : X * (normalUnit S).val = hamiltonStep h ss X :=
      (x_mul_tail_of_zero hS).trans (hamiltonStepAlgHom_apply h ss entireNormal)
    have e := poleStandardStep_clear h ss m hF.1
    rw [← eX, mul_pow, mul_assoc] at e
    intro j hj
    have he := congrArg (coeff (j+m)) e
    rw [coeff_X_pow_mul, coeff_X_pow_mul] at he
    rw [Subalgebra.coe_mul,Subalgebra.coe_pow,hamiltonStepAlgHom_apply]
    exact ((JetEq.refl _).mul fix.symm _ hj).trans he
  have ed : JetEq (m+1) (D (normalUnit S ^ m * f)) (D (S f)) := by
    unfold D
    rw [strictTransport_pull, strictTransport_pull _ _ (S f)]
    exact en'.pull_input _ _
  rw [map_mul,map_pow] at ed
  have u : IsUnit (deckPull d (0,1) U) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
    suffices coeff 0 (deckPull d (0,1) U) = 1 by rw [this]; exact isUnit_one
    funext z
    rw [coeff_deckStep, show coeff 0 U = 1 by rw [show U = tail s.T from rfl, coeff_tail, s.normal_one]]
    simp
  apply eqBelow_mul_unit_cancel (u.pow m)
  rw [← deckPull_pow, ← deck_mul, eA, deckPull_pow, ← mul_assoc, ← mul_pow, mul_comm _ (bareNormal d)]
  refine ((strictTransport_deck (completion_spec h) hs htt f).mono (by omega)).trans ?_
  refine JetEq.symm (((en.pow m).mul (.refl A)).trans ?_)
  rw [mul_pow, mul_comm (U^m), mul_assoc, eA]
  exact ed

theorem harmonic_residue_periodic (hF : IsPolarClass h (-b*d.n) m F) {K : Series}
    (hK : ∀ l, deckPull d l K = K) :
    let f := coeff m (K * (transportChart h hs).numerator m F)
    Function.Periodic f 1 ∧ Function.Periodic f d.τ := by
  intro f
  refine ⟨(PeriodicSeries.mul (PeriodicSeries.deck_iff.mpr (hK (1,0)))
    (numerator_horizontal hs hF)) m, ?_⟩
  intro z
  have e := (JetEq.refl K).mul (numerator_vertical hs hF) m (by omega)
  rw [← hK (0,1)] at e
  rw [← deck_mul, hK, mul_left_comm, bareNormal, ← map_pow, coeff_C_mul] at e
  have ez := congrFun e z
  rw [coeff_deckStep, Pi.mul_apply, Pi.pow_apply] at ez
  exact mul_left_cancel₀ (pow_ne_zero _ (by simp [factor_step])) ez

end FormalNeighborhoods
