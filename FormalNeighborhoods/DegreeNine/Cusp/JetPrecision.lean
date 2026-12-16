module

public import FormalNeighborhoods.DegreeNine.Cusp.Precision

/-!
# Precision of Laurent jets under wall actions

A Laurent jet has both a transverse height and an elliptic Fourier mode.
Height-dependent agreement bounds propagate through the wall action and its
exponential. The weight-zero deck correction also admits a finite precision rule.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods.LaurentDifference

theorem CuspAgree.sum {ι : Type*} (s : Finset ι) {U V : ι → CuspSeries} {B : ℤ}
    (h : ∀ i ∈ s, CuspAgree B (U i) (V i)) : CuspAgree B (∑ i ∈ s, U i) (∑ i ∈ s, V i) := by
  intro n hn
  rw [HahnSeries.coeff_sum,HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi n hn

private theorem lower_order_sum {ι : Type*} (s : Finset ι) {U : ι → CuspSeries} {b : ℤ}
    (h : ∀ i ∈ s, (b : WithTop ℤ) ≤ (U i).orderTop) :
    (b : WithTop ℤ) ≤ (∑ i ∈ s, U i).orderTop := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro n hn
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun i hi ↦ HahnSeries.coeff_eq_zero_of_lt_orderTop (hn.trans_le (h i hi))

private theorem cuspConstant_order (c : ℚ) : 0 ≤ (cuspConstant c).orderTop := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro n hn
  change (HahnSeries.single 0 c).coeff n = 0
  have h : n < 0 := by exact_mod_cast hn
  exact HahnSeries.coeff_single_of_ne h.ne

private theorem cuspConstant_inv_order (c : ℚ) : 0 ≤ ((cuspConstant c)⁻¹).orderTop := by
  change 0 ≤ ((HahnSeries.single 0 c)⁻¹ : CuspSeries).orderTop
  rw [HahnSeries.inv_single,neg_zero]
  exact cuspConstant_order c⁻¹

/-- A linear lower bound on cusp orders, with allowance `D` per transverse degree up to `M`. -/
def CuspJetLower (M : ℕ) (D : ℤ) (U : ℕ → ℤ → CuspSeries) : Prop :=
  ∀ j ≤ M, ∀ p : ℤ, ((-D*j : ℤ) : WithTop ℤ) ≤ (U j p).orderTop

/-- Coefficientwise agreement of two jets through exponent `B - D*j` at each transverse degree
`j` up to `M`. -/
def CuspJetAgree (M : ℕ) (D B : ℤ) (U V : ℕ → ℤ → CuspSeries) : Prop :=
  ∀ j ≤ M, ∀ p : ℤ, CuspAgree (B-D*j) (U j p) (V j p)

/-- In the weighted jet cutoff, every multiplication preserves the same
precision allowance after its increase in normal degree. -/
theorem wallCuspAction_precision {M : ℕ} {D B : ℤ} {H H' : ℕ → CuspSeries}
    {U U' : ℕ → ℤ → CuspSeries} (s : ℚ) (a : ℕ)
    (hH : ∀ j ≤ M, ((-D*j : ℤ) : WithTop ℤ) ≤ (H j).orderTop)
    (hH' : ∀ j ≤ M, ((-D*j : ℤ) : WithTop ℤ) ≤ (H' j).orderTop)
    (hHA : ∀ j ≤ M, CuspAgree (B-D*j) (H j) (H' j))
    (hU : CuspJetLower M D U) (hU' : CuspJetLower M D U')
    (hUA : CuspJetAgree M D B U U') :
    CuspJetLower M D (wallCuspAction H s a U) ∧ CuspJetLower M D (wallCuspAction H' s a U') ∧
      CuspJetAgree M D B (wallCuspAction H s a U) (wallCuspAction H' s a U') := by
  have scaledLower (V : ℕ → ℤ → CuspSeries) (hV : CuspJetLower M D V) (j : ℕ) (hj : j ≤ M) (p : ℤ) (c : ℚ) :
      ((-D*j : ℤ) : WithTop ℤ) ≤ (cuspConstant c*V j p).orderTop := by
    have h := add_le_add (cuspConstant_order c) (hV j hj p)
    simpa only [zero_add] using h.trans HahnSeries.orderTop_add_le_mul
  have hLower (F : ℕ → CuspSeries) (hF : ∀ j ≤ M, ((-D*j : ℤ) : WithTop ℤ) ≤ (F j).orderTop)
      (V : ℕ → ℤ → CuspSeries) (hV : CuspJetLower M D V) : CuspJetLower M D (wallCuspAction F s a V) := by
    intro j hj p
    unfold wallCuspAction
    apply lower_order_sum
    intro k hk
    have hK := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    have h := add_le_add (hF k.1 (by omega)) (scaledLower V hV k.2 (by omega)
      (p+⌊s*k.1⌋) ((k.1 : ℚ)*((p+⌊s*k.1⌋ : ℤ) : ℚ)+(⌊s*k.1⌋ : ℚ)*((k.2 : ℚ)-a)))
    have he : -D*(k.1 : ℤ)+ -D*(k.2 : ℤ) = -D*j := by rw [← mul_add]; congr 1; exact_mod_cast hK
    rw [← WithTop.coe_add,he] at h
    exact h.trans HahnSeries.orderTop_add_le_mul
  refine ⟨hLower H hH U hU,hLower H' hH' U' hU',fun j hj p ↦ ?_⟩
  unfold wallCuspAction
  apply CuspAgree.sum
  intro k hk
  have hK := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
  have hCut : B-D*(j : ℤ) = B-D*(k.1 : ℤ)-D*(k.2 : ℤ) := by
    rw [sub_sub,← mul_add]
    congr 2
    exact_mod_cast hK.symm
  let l : ℤ := ⌊s*k.1⌋
  let c : ℚ := (k.1 : ℚ)*((p+l : ℤ) : ℚ)+(l : ℚ)*((k.2 : ℚ)-a)
  change CuspAgree (B-D*j) (H k.1*(cuspConstant c*U k.2 (p+l))) (H' k.1*(cuspConstant c*U' k.2 (p+l)))
  apply CuspAgree.mul (hH k.1 (by omega)) (hH' k.1 (by omega))
    (scaledLower U hU k.2 (by omega) _ c) (scaledLower U' hU' k.2 (by omega) _ c)
  · rw [hCut]
    exact (hHA k.1 (by omega)).mono (by ring_nf; omega)
  · apply CuspAgree.shift
    rw [hCut]
    exact (hUA k.2 (by omega) (p+l)).mono (by ring_nf; omega)

/-- The exponential of a ray action preserves the height-dependent precision of the Laurent
jets. -/
theorem wallCuspFlow_precision {M : ℕ} {D B : ℤ} {H H' : ℕ → CuspSeries}
    {U U' : ℕ → ℤ → CuspSeries} (s : ℚ) (a : ℕ)
    (hH : ∀ j ≤ M, ((-D*j : ℤ) : WithTop ℤ) ≤ (H j).orderTop)
    (hH' : ∀ j ≤ M, ((-D*j : ℤ) : WithTop ℤ) ≤ (H' j).orderTop)
    (hHA : ∀ j ≤ M, CuspAgree (B-D*j) (H j) (H' j))
    (hU : CuspJetLower M D U) (hU' : CuspJetLower M D U')
    (hUA : CuspJetAgree M D B U U') :
    CuspJetLower M D (wallCuspFlow H s a U) ∧ CuspJetLower M D (wallCuspFlow H' s a U') ∧
      CuspJetAgree M D B (wallCuspFlow H s a U) (wallCuspFlow H' s a U') := by
  let A := wallCuspAction H s a
  let A' := wallCuspAction H' s a
  have hIter (n : ℕ) : CuspJetLower M D (A^[n] U) ∧ CuspJetLower M D (A'^[n] U') ∧
      CuspJetAgree M D B (A^[n] U) (A'^[n] U') := by
    induction n with
    | zero => exact ⟨hU,hU',hUA⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact wallCuspAction_precision s a hH hH' hHA ih.1 ih.2.1 ih.2.2
  have hLower (F : ℕ → CuspSeries) (V : ℕ → ℤ → CuspSeries)
      (hV : ∀ n : ℕ, CuspJetLower M D ((wallCuspAction F s a)^[n] V)) :
      CuspJetLower M D (wallCuspFlow F s a V) := by
    intro j hj p
    unfold wallCuspFlow
    apply lower_order_sum
    intro i hi
    have h := add_le_add (cuspConstant_inv_order (i.factorial : ℚ)) (hV i j hj p)
    exact (by simpa only [zero_add] using h.trans HahnSeries.orderTop_add_le_mul)
  refine ⟨hLower H U (fun n ↦ (hIter n).1),hLower H' U' (fun n ↦ (hIter n).2.1),fun j hj p ↦ ?_⟩
  unfold wallCuspFlow
  apply CuspAgree.sum
  intro i hi
  apply CuspAgree.mul (l := 0) (r := -D*j) (cuspConstant_inv_order _) (cuspConstant_inv_order _)
    ((hIter i).1 j hj p) ((hIter i).2.1 j hj p) (CuspAgree.refl _ _)
  simpa only [sub_zero] using (hIter i).2.2 j hj p

/-- The positive-weight deck correction in mode `p` only needs input modes of absolute value at
most `|p|` through the same Laurent cutoff. -/
theorem positiveCuspSeries_precision {k : ℕ} [NeZero k] (L : ℕ) {B : ℤ}
    {R R' : ℤ → CuspSeries} (p : ℤ)
    (hR : ∀ q : ℤ, q.natAbs ≤ p.natAbs → CuspAgree B (R q) (R' q)) :
    CuspAgree B (positiveCuspSeries k L R p) (positiveCuspSeries k L R' p) := by
  let e := Int.divModEquiv k
  let w (j : ℤ) := cuspMono ((L : ℤ)*j^2)
  let r (j : ℤ) := residueIndex k (e p).2 j
  let n := (e p).1
  have hr : r n = p := by
    change (Int.divModEquiv k).symm (Int.divModEquiv k p) = p
    exact (Int.divModEquiv k).symm_apply_apply p
  have hOne (j : ℤ) (hj : (0 ≤ j ∧ j ≤ n) ∨ (n ≤ j ∧ j < 0)) :
      CuspAgree B (w p*(R (r j)/w (r j))) (w p*(R' (r j)/w (r j))) := by
    have h := (residueIndex_geometric_bounds (e p).2 n).2 j hj
    change (r j).natAbs ≤ (r n).natAbs at h
    rw [hr] at h
    have he : 0 ≤ (L : ℤ)*(p^2-(r j)^2) := by
      have h' : |r j| ≤ |p| := by
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
        exact_mod_cast h
      rw [← sq_abs p,← sq_abs (r j)]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h' _))
    have eq (S : ℤ → CuspSeries) : w p*(S (r j)/w (r j)) =
        HahnSeries.single ((L : ℤ)*(p^2-(r j)^2)) 1 * S (r j) := by
      change HahnSeries.single ((L : ℤ)*p^2) 1 * (S (r j) / HahnSeries.single ((L : ℤ)*(r j)^2) 1) = _
      rw [div_eq_mul_inv,HahnSeries.inv_single,inv_one,mul_comm (S (r j)),← mul_assoc,HahnSeries.single_mul_single,one_mul]
      rw [show (L : ℤ)*p^2+(-((L : ℤ)*(r j)^2)) = (L : ℤ)*(p^2-(r j)^2) by ring]
    rw [eq R,eq R']
    exact CuspAgree.shift ((hR (r j) h).mono (by omega)) 1
  change CuspAgree B (w p*backwardsSum (fun j ↦ R (r j)/w (r j)) n)
    (w p*backwardsSum (fun j ↦ R' (r j)/w (r j)) n)
  cases hn : n with
  | ofNat u =>
    simp only [backwardsSum,mul_neg,Finset.mul_sum]
    intro d hd
    rw [HahnSeries.coeff_neg,HahnSeries.coeff_neg]
    congr 1
    exact CuspAgree.sum (Finset.range u) (fun j hj ↦ hOne (j : ℤ)
      (Or.inl ⟨by positivity,by
        rw [hn]
        change (j : ℤ) ≤ (u : ℤ)
        exact_mod_cast (Finset.mem_range.mp hj).le⟩)) d hd
  | negSucc u =>
    simp only [backwardsSum,Finset.mul_sum]
    exact CuspAgree.sum (Finset.range (u+1)) (fun j hj ↦ hOne (-(j : ℤ)-1)
      (Or.inr ⟨by have := Finset.mem_range.mp hj; omega,by omega⟩))

theorem cuspGeo_neg_step {d : ℤ} (hd : d ≠ 0) (P : CuspSeries) :
    P/((1 : CuspSeries)-cuspMono (-d)) = -(cuspMono d * (P/((1 : CuspSeries)-cuspMono d))) := by
  have h : (1 : CuspSeries)-cuspMono (-d) = -(cuspMono (-d) * (1-cuspMono d)) := by
    rw [mul_sub,mul_one]
    change _ = -(cuspMono (-d) - HahnSeries.single (-d) (1 : ℚ)*HahnSeries.single d 1)
    rw [HahnSeries.single_mul_single,neg_add_cancel,one_mul]
    change 1-cuspMono (-d) = -(cuspMono (-d) - 1)
    ring
  have hProd : cuspMono d * cuspMono (-d) = 1 := by
    change (HahnSeries.single d (1 : ℚ)) * (HahnSeries.single (-d) 1) = 1
    rw [HahnSeries.single_mul_single,add_neg_cancel,one_mul]
    rfl
  have hN : (1 : CuspSeries)-cuspMono d ≠ 0 := one_sub_cuspMono_ne_zero hd
  apply (div_eq_iff (one_sub_cuspMono_ne_zero (neg_ne_zero.mpr hd))).mpr
  rw [h,neg_mul_neg]
  calc
    P = (P/((1 : CuspSeries)-cuspMono d))*((1 : CuspSeries)-cuspMono d) := (div_mul_cancel₀ _ hN).symm
    _ = _ := by
      calc
        _ = (cuspMono d*cuspMono (-d))*((P/(1-cuspMono d))*(1-cuspMono d)) := by rw [hProd,one_mul]
        _ = _ := by ring

/-- In both signs of the zero-level correction only earlier coefficients are
read. -/
theorem cuspGeo_any_agree {d B l : ℤ} (hd : d ≠ 0) {P P' : CuspSeries}
    (hP : CuspAgree B P P') (hl : (l : WithTop ℤ) ≤ P.orderTop) (hl' : (l : WithTop ℤ) ≤ P'.orderTop) :
    CuspAgree B (P/((1 : CuspSeries)-cuspMono d)) (P'/((1 : CuspSeries)-cuspMono d)) := by
  rcases lt_or_gt_of_ne hd with hd | hd
  · have hd' : -d ≠ 0 := neg_ne_zero.mpr hd.ne
    rw [← neg_neg d, cuspGeo_neg_step hd' P,cuspGeo_neg_step hd' P']
    intro n hn
    rw [HahnSeries.coeff_neg,HahnSeries.coeff_neg]
    congr 1
    exact CuspAgree.shift ((cuspGeo_pow_agree (by omega : 0 < -d) hP hl hl').mono (by omega)) 1 n hn
  · exact cuspGeo_pow_agree hd hP hl hl'

end DegreeNine
