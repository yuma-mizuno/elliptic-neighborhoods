module

public import FormalNeighborhoods.Polar.Tower
public import FormalNeighborhoods.Polar.Value
public import FormalNeighborhoods.Theta.Pullback

/-! The inverse of the standard projection is obtained one pole at a time. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries WallConstantTerm
variable {d : Data} {h : Walls d} {μ : ℝ} {M : ℕ} {F G : Series} {ss : List ℚ}

/-- Restrict a theta coordinate vector to the scalar and levels below its top height. -/
def lowerVector {n : ℕ} (x : ThetaVector n (M+1)) : ThetaVector n M :=
  (x.1, fun i ↦ x.2 ⟨i.1.castSucc, i.2⟩)

theorem lowerVector_sub {n : ℕ} (x y : ThetaVector n (M+1)) :
    lowerVector (x-y) = lowerVector x - lowerVector y := rfl

theorem lowerVector_X (hs : IsSlopeList d μ (M+1) ss) {tt : List ℚ}
    (ht : IsSlopeList d μ M tt) (h : Walls d) (F : Series) :
    lowerVector (standardValue h (M+1) ss (X * F)) = standardValue h M tt F := by
  refine Prod.ext (by simp [lowerVector, standardValue, transverseCT, coeff_succ_X_mul])
    (funext fun i ↦ ?_)
  let ξ : Walls d := coordinateWall i
  change transverseCT (M+1) (wallVariation h ξ ss * (X*F)) =
    transverseCT M (wallVariation h ξ tt * F)
  rw [transverseCT, transverseCT, mul_left_comm, coeff_succ_X_mul]
  rw [(wallVariation_depth h ξ ht hs (Nat.le_succ M)).mul
    (show AgreeBelow (M+1) F F from fun _ _ ↦ rfl) M (Nat.lt_succ_self _)]

private theorem vector_ext {x y : ThetaVector d.n (M+1)}
    (lo : lowerVector x = lowerVector y)
    (hi : (thetaLevel d x (M+1) le_rfl).val = (thetaLevel d y (M+1) le_rfl).val) : x = y := by
  refine Prod.ext (show (lowerVector x).1 = (lowerVector y).1 from congrArg Prod.fst lo) (funext fun i ↦ ?_)
  rcases i with ⟨⟨k, hk⟩, j⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
  · have eq := Subtype.ext hi
    rw [thetaLevel_positive d le_rfl (Nat.succ_pos M),
      thetaLevel_positive d le_rfl (Nat.succ_pos M)] at eq
    exact congrFun ((normalizedBasis d (M+1) (Nat.succ_pos M)).injective eq) j
  · have he := congrArg Prod.snd lo
    exact congrFun he ⟨⟨k,hlt⟩,j⟩

theorem standardValue_injective (hs : IsSlopeList d μ M ss)
    (hF : IsPolarClass h μ M F) (hG : IsPolarClass h μ M G)
    (he : standardValue h M ss F = standardValue h M ss G) : F = G := by
  induction M generalizing ss F G with
  | zero =>
    have h₀ : coeff 0 F = coeff 0 G := by
      rw [← standard_top hs hF (standardValue_spec h _ ss hF.1),
        ← standard_top hs hG (standardValue_spec h _ ss hG.1), he]
    apply PowerSeries.ext
    intro j
    cases j with
    | zero => exact h₀
    | succ j => rw [hF.2.2.1 _ (by omega), hG.2.2.1 _ (by omega)]
  | succ M ih =>
    have h₀ : coeff 0 F = coeff 0 G := by
      rw [← standard_top hs hF (standardValue_spec h _ ss hF.1),
        ← standard_top hs hG (standardValue_spec h _ ss hG.1), he]
    obtain ⟨tt, ht⟩ := exists_isSlopeList d μ M
    have hz : coeff 0 (F-G) = 0 := by rw [map_sub, h₀, sub_self]
    have hz' : coeff 0 (F-F) = 0 := by rw [sub_self, map_zero]
    have e : standardValue h M tt (Series.tail (F-G)) =
        standardValue h M tt (Series.tail (F-F)) := by
      rw [← lowerVector_X hs ht, ← lowerVector_X hs ht,
        x_mul_tail_of_zero hz, x_mul_tail_of_zero hz', standardValue_sub h _ ss hF.1 hG.1,
        standardValue_sub h _ ss hF.1 hF.1, he]
    have et := ih ht ((hF.sub hG).tail hz) ((hF.sub hF).tail hz') e
    apply sub_eq_zero.mp
    rw [← x_mul_tail_of_zero hz, et, x_mul_tail_of_zero hz', sub_self]

theorem standardValue_surjective (hs : IsSlopeList d μ M ss)
    (leading : ∀ b (f : ThetaPiece d b), ∃ H, IsPolarClass h μ b H ∧ coeff 0 H = f.val)
    (x : ThetaVector d.n M) :
    ∃ F, IsPolarClass h μ M F ∧ standardValue h M ss F = x := by
  induction M generalizing ss with
  | zero =>
    obtain ⟨F, hF, hf⟩ := leading 0 (thetaLevel d x 0 le_rfl)
    have ht := (standard_top hs hF (standardValue_spec h _ ss hF.1)).trans hf
    refine ⟨F, hF, Prod.ext ?_ (funext fun i ↦ ?_)⟩
    · simpa only [thetaLevel, ↓reduceDIte] using congrFun ht 0
    · have hp := thetaIndex_positive i
      omega
  | succ M ih =>
    obtain ⟨F,hF,hf⟩ := leading _ (thetaLevel d x (M+1) le_rfl)
    obtain ⟨tt, ht⟩ := exists_isSlopeList d μ M
    obtain ⟨G, hG, he⟩ := ih ht (lowerVector (standardValue h (M+1) ss F) - lowerVector x)
    have hFG := hF.sub hG.raise
    refine ⟨F-X*G,hFG,vector_ext ?_ ?_⟩
    · rw [standardValue_sub h _ ss hF.1 hG.raise.1, lowerVector_sub, lowerVector_X hs ht, he,
        sub_sub_cancel]
    · rw [standard_top hs hFG (standardValue_spec h _ ss hFG.1), map_sub, coeff_zero_X_mul,
        sub_zero, hf]

theorem existsUnique_polarProjection_of_leading (h : Walls d) (μ : ℝ) (M : ℕ)
    (leading : ∀ b (f : ThetaPiece d b), ∃ H, IsPolarClass h μ b H ∧ coeff 0 H = f.val)
    {ss : List ℚ} (hs : IsSlopeList d μ M ss) :
    ∃ e : {F // IsPolarClass h μ M F} ≃ ThetaVector d.n M,
      ∀ F x, IsStandardValue h M ss F.val x ↔ e F = x := by
  let f : {F // IsPolarClass h μ M F} → ThetaVector d.n M := fun F ↦ standardValue h M ss F.val
  have bi : Function.Bijective f := by
    refine ⟨fun F G he ↦ Subtype.ext (standardValue_injective hs F.2 G.2 he), fun x ↦ ?_⟩
    obtain ⟨F,hF,he⟩ := standardValue_surjective hs leading x
    exact ⟨⟨F,hF⟩,he⟩
  refine ⟨Equiv.ofBijective f bi, fun F x ↦ ⟨fun hx ↦ hx.eq.symm, ?_⟩⟩
  rintro rfl
  exact standardValue_spec h M ss F.2.1

end FormalNeighborhoods
