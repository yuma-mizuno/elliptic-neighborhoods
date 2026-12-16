module

public import FormalNeighborhoods.DegreeNine.Cusp.JetPrecision
public import FormalNeighborhoods.DegreeNine.Cusp.Polar.Envelope
import FormalNeighborhoods.DegreeNine.Cusp.TestBounds

/-!
# Finite precision for the polar obstruction

The degree-dependent cutoff at width 1080 controls the effects of the wall
product and the deck correction on polar jets. Gaussian support bounds
identify the modes sufficient for each obstruction coefficient.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

/-- The width-1080 Laurent cutoff at transverse degree zero, before subtracting the per-degree
precision allowance. -/
def testJetBudget (m : ℕ) : ℤ := 1080*(10+6*(5-(m : ℤ)))+120+1215*m

/-- Agreement through the test cutoff in each transverse degree, across all elliptic modes of
the truncated polar jet. -/
def CuspJetApprox (m M : ℕ) (u U : ℕ → ℤ → CuspSeries) : Prop :=
  CuspJetAgree M 1215 (testJetBudget m) u U

theorem testJetBudget_eq (m j : ℕ) :
    ((testJetBudget m-1215*j : ℤ) : ℚ) = 1080*jetCutoff m j := by
  unfold testJetBudget jetCutoff testCutoff
  push_cast
  ring

theorem testJetBudget_nonneg {m : ℕ} (hm : m ≤ 5) : 0 ≤ testJetBudget m := by
  unfold testJetBudget
  omega

theorem CuspJetApprox.lower {m M : ℕ} (hm : m ≤ 5)
    {u U : ℕ → ℤ → CuspSeries} (h : CuspJetApprox m M u U) (hU : CuspJetLower M 1215 U) :
    CuspJetLower M 1215 u := by
  intro j hj p
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro d hd
  have hd' : d < -(1215 : ℤ)*j := by exact_mod_cast hd
  have hB := testJetBudget_nonneg hm
  rw [h j hj p d (by omega)]
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hd.trans_le (hU j hj p))

theorem GaussianCuspBound.testLower {a M : ℕ} {U : ℕ → ℤ → CuspSeries}
    (hU : GaussianCuspBound 1080 0 a M U) : CuspJetLower M 1215 U := by
  intro j hj p
  exact (by exact_mod_cast cuspModeOrder_test_lower a j p : (-(1215 : ℤ)*j : WithTop ℤ) ≤ _).trans (hU j hj p)

/-- In the coefficient window, modes outside the fixed elliptic cutoff
vanish for any jet satisfying the Gaussian bound. -/
theorem GaussianCuspBound.testModeZero {m a M : ℕ} (hm : 2 ≤ m) (hM : m ≤ 5)
    (ha : 0 < a) (hA : a < m) (hMm : M ≤ m) {U : ℕ → ℤ → CuspSeries}
    (hU : GaussianCuspBound 1080 0 a M U) {j : ℕ} (hj : j ≤ M) {p : ℤ} (hp : 100 < |p|)
    (d : ℤ) (hd : d ≤ testJetBudget m-1215*j) : (U j p).coeff d = 0 := by
  have hE : d < cuspModeOrder 1080 0 a j p := by
    by_contra! h
    have h' : (cuspModeOrder 1080 0 a j p : ℚ) ≤ (testJetBudget m-1215*j : ℤ) := by
      exact_mod_cast h.trans hd
    rw [testJetBudget_eq] at h'
    exact (not_le_of_gt hp) (cuspModeOrder_test_abs_le_hundred hm hM ha hA (hj.trans hMm) h')
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((by exact_mod_cast hE : (d : WithTop ℤ) < _).trans_le (hU j hj p))

theorem CuspJetApprox.of_mode_window {m a M : ℕ} (hm : 2 ≤ m) (hM : m ≤ 5)
    (ha : 0 < a) (hA : a < m) (hMm : M ≤ m) {u U : ℕ → ℤ → CuspSeries}
    (hU : GaussianCuspBound 1080 0 a M U)
    (hu : ∀ j ≤ M, ∀ p : ℤ, 100 < |p| → u j p = 0)
    (h : ∀ j ≤ M, ∀ p : ℤ, |p| ≤ 100 → CuspAgree (testJetBudget m-1215*j) (u j p) (U j p)) :
    CuspJetApprox m M u U := by
  intro j hj p
  by_cases hp : |p| ≤ 100
  · exact h j hj p hp
  · intro d hd
    rw [hu j hj p (lt_of_not_ge hp),HahnSeries.coeff_zero,
      hU.testModeZero hm hM ha hA hMm hj (lt_of_not_ge hp) d hd]

/-- Agreement is preserved by the pole correction at the same normal
degree. In the zero-level case the input lower-order bound suffices. -/
theorem cuspCorrectionSeries_precision (W b : ℕ) (hW : 0 < W) {B l : ℤ} {R R' : ℤ → CuspSeries}
    (hR : ∀ p : ℤ, CuspAgree B (R p) (R' p))
    (hl : ∀ p : ℤ, (l : WithTop ℤ) ≤ (R p).orderTop)
    (hl' : ∀ p : ℤ, (l : WithTop ℤ) ≤ (R' p).orderTop)
    (p : ℤ) : CuspAgree B (cuspCorrectionSeries W b R p) (cuspCorrectionSeries W b R' p) := by
  unfold cuspCorrectionSeries
  by_cases hb : 0 < b
  · let _ : NeZero (9*b) := ⟨by omega⟩
    rw [dite_eq_left hb,dite_eq_left hb]
    exact positiveCuspSeries_precision _ _ fun q _ ↦ hR (-q)
  · rw [dite_eq_right hb,dite_eq_right hb]
    by_cases hp : p = 0
    · rw [ite_eq_left hp,ite_eq_left hp]
      exact CuspAgree.refl _ _
    · rw [ite_eq_right hp,ite_eq_right hp]
      have hWz : (W : ℤ) ≠ 0 := by exact_mod_cast hW.ne'
      exact cuspGeo_any_agree (mul_ne_zero hWz hp) (hR p) (hl p) (hl' p)

set_option maxHeartbeats 500000 in
theorem cuspWallProduct_precision {W m M a N : ℕ} {w w' : ℕ → ℤ → CuspSeries}
    {u U : ℕ → ℤ → CuspSeries}
    (hw : ∀ s ∈ slopes N, ∀ j ≤ M,
      ((-(1215 : ℤ)*j : ℤ) : WithTop ℤ) ≤ (wallCuspAmplitude W w s j).orderTop)
    (hw' : ∀ s ∈ slopes N, ∀ j ≤ M,
      ((-(1215 : ℤ)*j : ℤ) : WithTop ℤ) ≤ (wallCuspAmplitude W w' s j).orderTop)
    (hwa : ∀ s ∈ slopes N, ∀ j ≤ M, CuspAgree (testJetBudget m-1215*j)
      (wallCuspAmplitude W w s j) (wallCuspAmplitude W w' s j))
    (hu : CuspJetLower M 1215 u) (hU : CuspJetLower M 1215 U) (h : CuspJetApprox m M u U) :
    CuspJetLower M 1215 (cuspWallProduct W w a N u) ∧ CuspJetLower M 1215 (cuspWallProduct W w' a N U) ∧
      CuspJetApprox m M (cuspWallProduct W w a N u) (cuspWallProduct W w' a N U) := by
  unfold cuspWallProduct
  generalize he : slopes N = ss at hw hw' hwa ⊢
  clear he
  induction ss with
  | nil => exact ⟨hu,hU,h⟩
  | cons s ss ih =>
    obtain ⟨hv,hV,hvV⟩ := ih (fun s' hs' ↦ hw s' (List.mem_cons_of_mem _ hs'))
      (fun s' hs' ↦ hw' s' (List.mem_cons_of_mem _ hs'))
      (fun s' hs' ↦ hwa s' (List.mem_cons_of_mem _ hs'))
    exact wallCuspFlow_precision s a (hw s (List.mem_cons_self ..)) (hw' s (List.mem_cons_self ..))
      (hwa s (List.mem_cons_self ..)) hv hV hvV

/-- The coefficient of the truncated obstruction convolution over complementary transverse
heights and modes from −100 to 100. -/
def finiteCuspObstructionCoeff (m : ℕ) (D V : ℕ → ℤ → CuspSeries) (d : ℤ) : ℚ :=
  ∑ j ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ p ∈ Finset.Icc (-100 : ℤ) 100,
    (D j.1 p * V j.2 (-p)).coeff d

/-- At the CT stage the complementary normal degrees supply precisely the
two Laurent lower bounds needed for finite multiplication. -/
theorem finiteCuspObstructionCoeff_precision {m : ℕ} {D D' V V' : ℕ → ℤ → CuspSeries}
    (hD : CuspJetLower m 1215 D) (hD' : CuspJetLower m 1215 D')
    (hV : CuspJetLower m 1215 V) (hV' : CuspJetLower m 1215 V')
    (hDD' : CuspJetApprox m m D D') (hVV' : CuspJetApprox m m V V')
    {d : ℤ} (hd : d ≤ testJetBudget m-1215*m) :
    finiteCuspObstructionCoeff m D V d = finiteCuspObstructionCoeff m D' V' d := by
  unfold finiteCuspObstructionCoeff
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  have hm := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  have h₁ : j.1 ≤ m := by omega
  have h₂ : j.2 ≤ m := by omega
  have he (u v : ℕ) (h : u+v = m) : testJetBudget m-1215*(m : ℤ)-(-(1215 : ℤ)*v) =
      testJetBudget m-1215*u := by omega
  have hEq : CuspAgree (testJetBudget m-1215*m) (D j.1 p * V j.2 (-p)) (D' j.1 p * V' j.2 (-p)) := by
    apply CuspAgree.mul (hD _ h₁ _) (hD' _ h₁ _) (hV _ h₂ _) (hV' _ h₂ _)
    · rw [he j.1 j.2 hm]
      exact hDD' _ h₁ _
    · rw [he j.2 j.1 (by omega)]
      exact hVV' _ h₂ _
  exact hEq d hd

end DegreeNine
