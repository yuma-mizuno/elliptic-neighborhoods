module

public import FormalNeighborhoods.DegreeNine.Cusp.Matrix
public import FormalNeighborhoods.DegreeNine.Finite.Polynomial.Basic

/-!
# Finite shift formulas for the formal cusp matrix

For input rows of nonnegative order, only shifts whose quadratic exponent
lies below the cutoff can affect the product. At the heights under
consideration the range from −100 to 100 includes every such shift.
-/

@[expose] public section
noncomputable section

namespace DegreeNine.Finite
open Matrix
open scoped Matrix

private theorem cuspMatrixLaurent_nonneg {m : ℕ} [NeZero (9*m)] (L : ℕ)
    (p j : Fin (9*m)) : (0 : WithTop ℤ) ≤ (cuspMatrixLaurent L p j).orderTop := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro e he
  have he' : e < 0 := by exact_mod_cast he
  change ((cuspMatrixSeries L p j : LaurentSeries ℚ)).coeff e = 0
  rw [PowerSeries.coeff_coe, ite_eq_left he']

private def finiteMatrixEntry {m : ℕ} [NeZero (9*m)] (L : ℕ) (H : Finset ℤ)
    (p j : Fin (9*m)) : CuspSeries :=
  ∑ h ∈ H, HahnSeries.single (cuspRowExponent m p.val L h : ℤ) (cuspRowWeight p j h)

private theorem finiteMatrixEntry_nonneg {m : ℕ} [NeZero (9*m)] (L : ℕ) (H : Finset ℤ)
    (p j : Fin (9*m)) : (0 : WithTop ℤ) ≤ (finiteMatrixEntry L H p j).orderTop := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro e he
  have he' : e < 0 := by exact_mod_cast he
  rw [finiteMatrixEntry, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro h _
  exact HahnSeries.coeff_single_of_ne (by omega)

private theorem finiteMatrixEntry_agrees {m L : ℕ} [NeZero (9*m)] (hm : 2 ≤ m)
    (hL : 0 < L) (H : Finset ℤ) (B : ℤ) (p j : Fin (9*m))
    (hCut : ∀ h : ℤ, (cuspRowExponent m p.val L h : ℤ) ≤ B → h ∈ H) :
    CuspAgree B (finiteMatrixEntry L H p j) (cuspMatrixLaurent L p j) := by
  intro e he
  by_cases he₀ : e < 0
  · rw [HahnSeries.le_orderTop_iff_forall.mp (finiteMatrixEntry_nonneg L H p j) _ (by exact_mod_cast he₀),
      HahnSeries.le_orderTop_iff_forall.mp (cuspMatrixLaurent_nonneg L p j) _ (by exact_mod_cast he₀)]
  lift e to ℕ using le_of_not_gt he₀
  rw [finiteMatrixEntry, HahnSeries.coeff_sum]
  change (∑ h ∈ H, (HahnSeries.single (cuspRowExponent m p.val L h : ℤ) (cuspRowWeight p j h)).coeff e) =
    (HahnSeries.ofPowerSeries ℤ ℚ (cuspMatrixSeries L p j)).coeff (e : ℤ)
  rw [HahnSeries.ofPowerSeries_apply_coeff]
  simp only [HahnSeries.coeff_single, Nat.cast_inj, cuspMatrixSeries, PowerSeries.coeff_mk, eq_comm (a := e)]
  let F (h : ℤ) := if cuspRowExponent m p.val L h = e then cuspRowWeight p j h else 0
  have hIcc (h : ℤ) (hh : cuspRowExponent m p.val L h = e) : h ∈ Finset.Icc (-(e : ℤ)) e := by
    have hb := natAbs_le_cuspRowExponent hm p.val hL h
    rw [hh] at hb
    exact Finset.mem_Icc.mpr (by omega)
  change ∑ h ∈ H, F h = ∑ h ∈ Finset.Icc (-(e : ℤ)) e, F h
  let I := Finset.Icc (-(e : ℤ)) e
  have hl : ∑ h ∈ H ∩ I, F h = ∑ h ∈ H, F h :=
    Finset.sum_subset Finset.inter_subset_left fun h hh hn ↦
      ite_eq_right (fun he ↦ hn (Finset.mem_inter.mpr ⟨hh,hIcc h he⟩))
  have hr : ∑ h ∈ H ∩ I, F h = ∑ h ∈ I, F h :=
    Finset.sum_subset Finset.inter_subset_right fun h hh hn ↦
      ite_eq_right (fun he' ↦ hn (Finset.mem_inter.mpr ⟨hCut h (by rw [he']; exact he),hh⟩))
  exact hl.symm.trans hr

/-- In the coefficient window, a normalized cusp matrix row acts by a finite
sum of monomial shifts of the input vector. -/
theorem cuspMatrixLaurent_mulVec_finite {m L : ℕ} [NeZero (9*m)] (hm : 2 ≤ m)
    (hL : 0 < L) (H : Finset ℤ) (B : ℤ) (p : Fin (9*m))
    {Y : Fin (9*m) → CuspSeries} (hY : ∀ j, (0 : WithTop ℤ) ≤ (Y j).orderTop)
    (hCut : ∀ h : ℤ, (cuspRowExponent m p.val L h : ℤ) ≤ B → h ∈ H) :
    CuspAgree B
      (∑ h ∈ H, HahnSeries.single (cuspRowExponent m p.val L h : ℤ)
        (((cuspRowDifference m p.val : ℚ) + 9*((m : ℚ)-1)*(h : ℚ)) / cuspRowDifference m p.val) *
          Y (cuspRowColumn p h))
      ((cuspMatrixLaurent L *ᵥ Y) p) := by
  have hSum :
      (∑ h ∈ H, HahnSeries.single (cuspRowExponent m p.val L h : ℤ)
        (((cuspRowDifference m p.val : ℚ) + 9*((m : ℚ)-1)*(h : ℚ)) / cuspRowDifference m p.val) *
          Y (cuspRowColumn p h)) =
      ∑ j, finiteMatrixEntry L H p j * Y j := by
    simp_rw [finiteMatrixEntry, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_eq_single (cuspRowColumn p h)]
    · simp [cuspRowWeight]
    · intro j _ hj
      simp [cuspRowWeight, Ne.symm hj]
    · simp
  rw [hSum]
  apply CuspAgree.sum
  intro j _
  exact CuspAgree.mul (finiteMatrixEntry_nonneg L H p j) (cuspMatrixLaurent_nonneg L p j)
    (hY j) (hY j) (by simpa only [sub_zero] using finiteMatrixEntry_agrees hm hL H B p j hCut) (CuspAgree.refl _ _)

/-- The quadratic exponent in a row excludes every shift beyond the finite
enumeration for the required width and coefficient window. -/
theorem cuspRowExponent_mem_cutoff {m L : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5)
    (hL : 0 < L) (p : ℕ) {B : ℤ} (hB : B ≤ cutoff m) (h : ℤ)
    (he : (cuspRowExponent m p L h : ℤ) ≤ B) :
    h ∈ Finset.Icc (-100 : ℤ) 100 := by
  let δ : ℤ := cuspRowDifference m p
  let D : ℤ := 9*((m : ℤ)-1)
  let c : ℤ := δ + D*h
  have hδ₀ : 0 ≤ δ := Int.natCast_nonneg _
  have hδ : δ ≤ 5 := by
    change (cuspRowDifference m p : ℤ) ≤ 5
    exact_mod_cast (cuspRowDifference_le m p).trans hm'
  have hD : 9 ≤ D := by dsimp only [D]; omega
  have hb : B ≤ 34560 := by unfold cutoff at hB; omega
  have hDegree : (c^2-δ^2).toNat ≤ cuspRowExponent m p L h :=
    Nat.le_mul_of_pos_left _ hL
  by_contra hn
  have hLarge : c ≤ -900 ∨ 900 ≤ c := by
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with hl | hr
    · have hneg : h ≤ -101 := by omega
      left
      dsimp only [c]
      nlinarith only [hδ, mul_nonneg (show 0 ≤ D-9 by omega)
        (show 0 ≤ -h by omega), hneg]
    · have hpos : 101 ≤ h := by omega
      right
      dsimp only [c]
      nlinarith only [hδ₀, mul_nonneg (show 0 ≤ D-9 by omega)
        (show 0 ≤ h by omega), hpos]
  have hs : 900^2 ≤ c^2 := by
    rcases hLarge with hneg | hpos
    · nlinarith only [mul_nonneg (show 0 ≤ -c-900 by omega) (show 0 ≤ -c+900 by omega)]
    · nlinarith only [mul_nonneg (show 0 ≤ c-900 by omega) (show 0 ≤ c+900 by omega)]
  have hds : δ^2 ≤ 25 := by
    nlinarith only [mul_nonneg (show 0 ≤ 5-δ by omega) (show 0 ≤ 5+δ by omega)]
  have hBound : c^2-δ^2 ≤ B := by omega
  omega

end DegreeNine.Finite
