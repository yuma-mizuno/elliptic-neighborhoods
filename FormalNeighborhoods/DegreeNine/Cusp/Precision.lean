module

public import FormalNeighborhoods.DegreeNine.Cusp.TestBounds

/-!
# Agreement of Laurent series below a cutoff

A cutoff is inclusive. Agreement through that exponent is preserved by
addition and has explicit rules for shifts, products, and multiplication by
a geometric series once lower orders are known.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

/-- Agreement of all Laurent coefficients up to an integer cutoff. -/
def CuspAgree (B : ℤ) (P Q : CuspSeries) : Prop :=
  ∀ n ≤ B, P.coeff n = Q.coeff n

theorem CuspAgree.mono {B B' : ℤ} {P Q : CuspSeries} (h : CuspAgree B P Q) (hB : B' ≤ B) :
    CuspAgree B' P Q := fun n hn ↦ h n (hn.trans hB)

theorem CuspAgree.refl (B : ℤ) (P : CuspSeries) : CuspAgree B P P := fun _ _ ↦ rfl

theorem CuspAgree.trans {B : ℤ} {P Q S : CuspSeries} (h : CuspAgree B P Q) (h' : CuspAgree B Q S) :
    CuspAgree B P S := fun n hn ↦ (h n hn).trans (h' n hn)

theorem CuspAgree.sub {B : ℤ} {P P' Q Q' : CuspSeries} (hP : CuspAgree B P P') (hQ : CuspAgree B Q Q') :
    CuspAgree B (P-Q) (P'-Q') := fun n hn ↦ by
  rw [HahnSeries.coeff_sub,HahnSeries.coeff_sub,hP n hn,hQ n hn]

theorem CuspAgree.shift {B e : ℤ} {P P' : CuspSeries} (h : CuspAgree (B-e) P P') (c : ℚ) :
    CuspAgree B (HahnSeries.single e c * P) (HahnSeries.single e c * P') := fun n hn ↦ by
  rw [HahnSeries.coeff_single_mul,HahnSeries.coeff_single_mul,h (n-e) (by omega)]

/-- Multiplication requires only coefficients in the interval delimited by
the other factor's certified lower order. -/
theorem CuspAgree.mul {B l r : ℤ} {P P' Q Q' : CuspSeries}
    (hPl : (l : WithTop ℤ) ≤ P.orderTop) (hP'l : (l : WithTop ℤ) ≤ P'.orderTop)
    (hQr : (r : WithTop ℤ) ≤ Q.orderTop) (hQ'r : (r : WithTop ℤ) ≤ Q'.orderTop)
    (hP : CuspAgree (B-r) P P') (hQ : CuspAgree (B-l) Q Q') :
    CuspAgree B (P*Q) (P'*Q') := fun n hn ↦ by
  rw [LaurentSeries.coeff_mul_eq_sum hPl hQr,LaurentSeries.coeff_mul_eq_sum hP'l hQ'r]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hd
  rw [hP d (by omega),hQ (n-d) (by omega)]

theorem one_sub_cuspMono_ne_zero {d : ℤ} (hd : d ≠ 0) : (1 : CuspSeries)-cuspMono d ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have he := congrArg (fun P : CuspSeries ↦ P.coeff 0) h
  change ((1 : CuspSeries).coeff 0) = (HahnSeries.single d (1 : ℚ)).coeff 0 at he
  rw [HahnSeries.coeff_one,ite_eq_left rfl,HahnSeries.coeff_single_of_ne (Ne.symm hd)] at he
  exact one_ne_zero he

private theorem cuspMono_weight_order {d : ℤ} (hd : 0 < d) :
    ((1 : CuspSeries)-cuspMono d).orderTop = 0 := by
  apply le_antisymm
  · apply HahnSeries.orderTop_le_of_coeff_ne_zero
    rw [HahnSeries.coeff_sub,HahnSeries.coeff_one,ite_eq_left rfl]
    change 1-(HahnSeries.single d (1 : ℚ)).coeff 0 ≠ 0
    rw [HahnSeries.coeff_single_of_ne hd.ne,sub_zero]
    exact one_ne_zero
  · apply HahnSeries.le_orderTop_iff_forall.mpr
    intro n hn
    rw [HahnSeries.coeff_sub,HahnSeries.coeff_one]
    have hn' : n < 0 := by exact_mod_cast hn
    rw [ite_eq_right hn'.ne]
    change 0-(HahnSeries.single d (1 : ℚ)).coeff n = 0
    rw [HahnSeries.coeff_single_of_ne (by omega : n ≠ d),sub_zero]

theorem cuspGeo_order {d : ℤ} (hd : 0 < d) :
    (((1 : CuspSeries)-cuspMono d)⁻¹).orderTop = 0 := by
  let P := (1 : CuspSeries)-cuspMono d
  have hP : P ≠ 0 := one_sub_cuspMono_ne_zero hd.ne'
  have h := HahnSeries.orderTop_mul (x := P) (y := P⁻¹)
  rw [mul_inv_cancel₀ hP,HahnSeries.orderTop_one,cuspMono_weight_order hd,zero_add] at h
  exact h.symm

theorem cuspGeo_pow_order {d : ℤ} (hd : 0 < d) {P : CuspSeries} {l : ℤ}
    (hP : (l : WithTop ℤ) ≤ P.orderTop) : (l : WithTop ℤ) ≤ (P/((1 : CuspSeries)-cuspMono d)).orderTop := by
  rw [div_eq_mul_inv,HahnSeries.orderTop_mul,cuspGeo_order hd,add_zero]
  exact hP

theorem cuspGeo_pow_rec {d : ℤ} (hd : 0 < d) (P : CuspSeries) (n : ℤ) :
    let Q := P / ((1 : CuspSeries)-cuspMono d)
    Q.coeff n = P.coeff n + Q.coeff (n-d) := by
  intro Q
  have hQ : ((1 : CuspSeries)-cuspMono d)*Q = P := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (one_sub_cuspMono_ne_zero hd.ne')
  rw [sub_mul,one_mul] at hQ
  have he := congrArg (fun P : CuspSeries ↦ P.coeff n) hQ
  rw [HahnSeries.coeff_sub] at he
  change Q.coeff n - (HahnSeries.single d (1 : ℚ)*Q).coeff n = P.coeff n at he
  rw [HahnSeries.coeff_single_mul,one_mul] at he
  exact sub_eq_iff_eq_add.mp he

theorem cuspGeo_pow_cutoff {d : ℤ} (hd : 0 < d) {P : CuspSeries} {l : ℤ}
    (hP : (l : WithTop ℤ) ≤ P.orderTop) (n : ℤ) (N : ℕ) (hN : n-(N : ℤ)*d < l) :
    (P/((1 : CuspSeries)-cuspMono d)).coeff n =
      ∑ i ∈ Finset.range N, P.coeff (n-(i : ℤ)*d) := by
  induction N generalizing n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,sub_zero] at hN
    rw [Finset.range_zero,Finset.sum_empty]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((by exact_mod_cast hN : (n : WithTop ℤ) < l).trans_le
      (cuspGeo_pow_order hd hP))
  | succ N ih =>
    rw [cuspGeo_pow_rec hd, Finset.sum_range_succ', ih (n-d) (by push_cast at hN; linarith)]
    simp only [Nat.cast_zero,zero_mul,sub_zero,Nat.cast_succ,add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ring

theorem cuspGeo_pow_agree {d B l : ℤ} (hd : 0 < d) {P P' : CuspSeries}
    (hP : CuspAgree B P P') (hl : (l : WithTop ℤ) ≤ P.orderTop) (hl' : (l : WithTop ℤ) ≤ P'.orderTop) :
    CuspAgree B (P/((1 : CuspSeries)-cuspMono d)) (P'/((1 : CuspSeries)-cuspMono d)) := by
  intro n hn
  let N := (n-l).toNat+1
  have hN : n-(N : ℤ)*d < l := by
    have h₀ : (n-l : ℤ) < N := by dsimp [N]; omega
    have h₁ : 0 ≤ (N : ℤ) := by positivity
    nlinarith [mul_nonneg h₁ (show 0 ≤ d-1 by omega)]
  rw [cuspGeo_pow_cutoff hd hl n N hN,cuspGeo_pow_cutoff hd hl' n N hN]
  refine Finset.sum_congr rfl fun i _ ↦ hP _ ?_
  have : (0 : ℤ) ≤ (i : ℤ)*d := by positivity
  omega

end DegreeNine
