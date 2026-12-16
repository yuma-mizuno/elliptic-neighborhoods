module

public import FormalNeighborhoods.Deformation.Input

/-!
# Weight slices of polynomial evaluations

The variables of a fixed weight give the linear part in that output weight, and the remaining part only involves smaller weights. Equality on the relevant variables therefore suffices to compare weighted evaluations.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Deformation
open MvPolynomial
variable {d : Data} {μ : ℝ} {m n : ℕ} {r k : ℕ}
variable {I J : Type} {w : I → ℕ} {v : J → ℕ} {p : MvPolynomial I ℂ}

/-- The input vector with only coordinates of weight strictly below the specified weight retained. -/
def lower (w : I → ℕ) (m : ℕ) (x : I → ℂ) : I → ℂ :=
  fun i ↦ if w i < m then x i else 0

/-- The input vector with only coordinates of the specified weight retained. -/
def row (w : I → ℕ) (m : ℕ) (x : I → ℂ) : I → ℂ :=
  fun i ↦ if w i = m then x i else 0

theorem single_of_weight (hw : ∀ i, 0 < w i) {a : I →₀ ℕ}
    (ha : a.weight w = m) {i : I} (hi : a i ≠ 0) (he : w i = m) :
    a = Finsupp.single i 1 := by
  have h := Finsupp.weight_sub_single_add (w := w) hi
  rw [ha,he,add_eq_right] at h
  have hz : a - Finsupp.single i 1 = 0 := by
    ext j
    have := Finsupp.le_weight w (hw j).ne' (a - Finsupp.single i 1)
    rw [h] at this
    exact Nat.eq_zero_of_le_zero this
  rw [← Finsupp.sub_add_single_one_cancel hi,hz,zero_add]

/-- Evaluation of a weighted-homogeneous polynomial splits into a linear function of the variables
of the same weight and a polynomial in lower-weight variables. -/
theorem decompose (hw : ∀ i, 0 < w i) (hp : IsWeightedHomogeneous w p m) :
    ∃ L : (I → ℂ) →ₗ[ℂ] ℂ, (∀ x, L (row w m x) = L x) ∧
      ∀ x, eval x p = L x + eval (lower w m x) p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0,fun _ ↦ rfl,fun _ ↦ by simp⟩
  | add p q _ _ a b =>
    obtain ⟨f,hf,ef⟩ := a
    obtain ⟨g,hg,eg⟩ := b
    exact ⟨f+g,fun x ↦ by rw [LinearMap.add_apply,hf,hg,LinearMap.add_apply],
      fun x ↦ by rw [map_add,ef,eg,LinearMap.add_apply,map_add]; ring⟩
  | monomial a r ha =>
    by_cases h : ∃ i, a i ≠ 0 ∧ w i = m
    · obtain ⟨i,hi,he⟩ := h
      rw [single_of_weight hw ha hi he]
      refine ⟨r • LinearMap.proj i,fun x ↦ ?_,fun x ↦ ?_⟩
      · simp [row,he]
      · simp [eval_monomial,Finsupp.prod_single_index,lower,he]
    · refine ⟨0,fun _ ↦ rfl,fun x ↦ ?_⟩
      rw [LinearMap.zero_apply,zero_add,eval_monomial,eval_monomial]
      apply congrArg (r * ·)
      apply Finset.prod_congr rfl
      intro i hi
      have hn := Finsupp.mem_support_iff.mp hi
      have hl := (Finsupp.le_weight_of_ne_zero' w hn).trans_eq ha
      change x i ^ a i = lower w m x i ^ a i
      simp [lower,lt_of_le_of_ne hl (fun e ↦ h ⟨i,hn,e⟩)]

theorem eval_congr_le (hw : ∀ i, 0 < w i) (hp : IsWeightedHomogeneous w p m)
    {x y : I → ℂ} (h : ∀ i, w i ≤ m → x i = y i) : eval x p = eval y p := by
  obtain ⟨L,hl,el⟩ := decompose hw hp
  have hr : row w m x = row w m y := by
    funext i; unfold row; split
    · exact h i (by omega)
    · rfl
  have he : lower w m x = lower w m y := by
    funext i; unfold lower; split
    · exact h i (by omega)
    · rfl
  rw [el,el y,he,← hl x,hr,hl]

end FormalNeighborhoods.Deformation
