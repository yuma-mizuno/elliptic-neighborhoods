module

public import FormalNeighborhoods.Polar.Projection

/-! Transport of multiplication through the standard coordinates of full sections. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries WallConstantTerm
variable {d : Data} {h : Walls d} {μ : ℝ} {a b : ℕ} {F G : Series} {x y : ThetaVector d.n a}

theorem IsPoleNumerator.smul (hF : IsPoleNumerator h μ a F) (c : ℂ) :
    IsPoleNumerator h μ a (c • F) := by
  refine ⟨hF.1.smul c, ?_, fun m ss hs ↦ ?_⟩
  · intro j z
    simp only [coeff_smul, Pi.smul_apply, hF.2.1 j z]
  · apply PowerSeries.jet_eq_jet_iff.mpr
    intro j hj
    rw [poleStandardStep_smul h ss a hF.1, coeff_smul, coeff_smul,
      PowerSeries.jet_eq_jet_iff.mp (hF.2.2 m ss hs) j hj]

theorem IsPoleNumerator.mul (hF : IsPoleNumerator h μ a F) (hG : IsPoleNumerator h μ b G) :
    IsPoleNumerator h μ (a+b) (F*G) := by
  refine ⟨hF.1.mul hG.1, hF.2.1.mul hG.2.1, fun m ss hs ↦ ?_⟩
  rw [poleStandardStep_mul h ss a b hF.1 hG.1]
  exact PowerSeries.jet_eq_jet_iff.mpr (AgreeBelow.mul
    (PowerSeries.jet_eq_jet_iff.mp (hF.2.2 m ss hs)) (PowerSeries.jet_eq_jet_iff.mp (hG.2.2 m ss hs)))

theorem IsStandardLift.sub (hF : IsStandardLift h μ a F x) (hG : IsStandardLift h μ a G y) :
    IsStandardLift h μ a (F-G) (x-y) := by
  refine ⟨hF.1.sub hG.1, fun ss hs ↦ ?_⟩
  rw [(hF.2 ss hs).eq, (hG.2 ss hs).eq, ← standardValue_sub h a ss hF.1.1 hG.1.1]
  exact standardValue_spec h a ss (hF.1.1.sub hG.1.1)

theorem IsStandardLift.smul (hF : IsStandardLift h μ a F x) (c : ℂ) :
    IsStandardLift h μ a (c • F) (c • x) := by
  refine ⟨hF.1.smul c, fun ss hs ↦ ?_⟩
  rw [(hF.2 ss hs).eq, ← standardValue_smul]
  exact standardValue_spec h a ss (hF.1.1.smul c)

theorem IsStandardLift.add (hF : IsStandardLift h μ a F x) (hG : IsStandardLift h μ a G y) :
    IsStandardLift h μ a (F+G) (x+y) := by
  simpa only [neg_one_smul, sub_neg_eq_add] using hF.sub (hG.smul (-1))

theorem IsStandardLift.unique_vector (hF : IsStandardLift h μ a F x)
    (hG : IsStandardLift h μ a F y) : x = y := by
  obtain ⟨ss,hs⟩ := exists_isSlopeList d μ a
  exact (hF.2 ss hs).eq.trans (hG.2 ss hs).eq.symm

theorem IsStandardLift.unique_series (hF : IsStandardLift h μ a F x)
    (hG : IsStandardLift h μ a G x) : F = G := by
  obtain ⟨ss,hs⟩ := exists_isSlopeList d μ a
  have he (U : Series) : AgreeBelow (a+1) (trunc (a+1) U : Series) U :=
    fun _ hj ↦ coeff_coe_trunc_of_lt hj
  have eq := standardValue_injective hs hF.1.trunc_polar hG.1.trunc_polar
    ((standardValue_agree h ss (he F)).trans ((hF.2 ss hs).eq.symm.trans
      ((hG.2 ss hs).eq.trans (standardValue_agree h ss (he G)).symm)))
  have ht := he F
  rw [eq] at ht
  exact fullLift_subsingleton h μ a F (show IsPoleNumerator h μ a F ∧ EqBelow _ F F from
    ⟨hF.1,rfl⟩) ⟨hG.1,PowerSeries.jet_eq_jet_iff.mpr fun j hj ↦
      ((he G j hj).symm.trans (ht j hj))⟩

theorem IsPoleNumerator.standard (hF : IsPoleNumerator h μ a F) :
    ∃ x, IsStandardLift h μ a F x := by
  obtain ⟨ss,hs⟩ := exists_isSlopeList d μ a
  exact ⟨standardValue h a ss F,hF,fun tt ht ↦ by
    rw [ht.eq hs]; exact standardValue_spec h a ss hF.1⟩

theorem standard_product_of_lifts (h : Walls d) (μ : ℝ) (a b : ℕ)
    (hl : ∀ m ≤ a+b, ∀ x, ∃! U, IsStandardLift h μ m U x) :
    ∃! α : ThetaProduct d.n a b, IsProjectedProduct (IsStandardLift h μ) α := by
  choose L hL using fun x ↦ (hl a (by omega) x).exists
  choose R hR using fun x ↦ (hl b (by omega) x).exists
  choose p hp using fun x y ↦ ((hL x).1.mul (hR y).1).standard
  have hmul {U V : Series} {x y} (hu : IsStandardLift h μ a U x) (hv : IsStandardLift h μ b V y) :
      IsStandardLift h μ (a+b) (U*V) (p x y) := by
    rw [hu.unique_series (hL x), hv.unique_series (hR y)]
    exact hp x y
  have hadd₁ (x x' y) : p (x+x') y = p x y + p x' y := by
    apply (hmul ((hL x).add (hL x')) (hR y)).unique_vector
    rw [add_mul]
    exact (hp x y).add (hp x' y)
  have hsmul₁ (c : ℂ) (x y) : p (c • x) y = c • p x y := by
    apply (hmul ((hL x).smul c) (hR y)).unique_vector
    rw [smul_mul_assoc]
    exact (hp x y).smul c
  have hadd₂ (x y y') : p x (y+y') = p x y + p x y' := by
    apply (hmul (hL x) ((hR y).add (hR y'))).unique_vector
    rw [mul_add]
    exact (hp x y).add (hp x y')
  have hsmul₂ (c : ℂ) (x y) : p x (c • y) = c • p x y := by
    apply (hmul (hL x) ((hR y).smul c)).unique_vector
    rw [mul_smul_comm]
    exact (hp x y).smul c
  refine ⟨LinearMap.mk₂ ℂ p hadd₁ hsmul₁ hadd₂ hsmul₂,
    ⟨hl, fun _ _ _ _ hu hv ↦ hmul hu hv⟩, fun β hβ ↦ ?_⟩
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact (hβ.2 _ _ _ _ (hL x) (hR y)).unique_vector (hp x y)

theorem existsUnique_standardProduct_of_leading (h : Walls d) (μ : ℝ) (a b : ℕ)
    (leading : ∀ m (f : ThetaPiece d m), ∃ H, IsPolarClass h μ m H ∧ coeff 0 H = f.val)
    (hlift : LiftsThrough h μ (a+b)) :
    ∃! α : ThetaProduct d.n a b, IsProjectedProduct (IsStandardLift h μ) α := by
  apply standard_product_of_lifts
  intro m hm x
  obtain ⟨ss,hs⟩ := exists_isSlopeList d μ m
  obtain ⟨F,hF,hx⟩ := standardValue_surjective hs leading x
  have hm' : LiftsThrough h μ m := fun j hj hjm ↦ hlift j hj (hjm.trans hm)
  obtain ⟨U,hU,he⟩ := hm'.matches_polarClass hF
  have hux : IsStandardLift h μ m U x := by
    refine ⟨hU, fun tt ht ↦ ?_⟩
    rw [ht.eq hs, ← hx, ← standardValue_agree h ss he]
    exact standardValue_spec h m ss hU.1
  exact ⟨U,hux,fun _ hv ↦ hv.unique_series hux⟩

end FormalNeighborhoods
