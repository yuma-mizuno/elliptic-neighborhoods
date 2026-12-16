module

public import TauCeti.RingTheory.LaurentSeries.Multiplication

/-! # Rational Laurent series and coefficient cutoffs -/

@[expose] public section
noncomputable section
namespace DegreeNine

/-- Formal Laurent series over the rationals in the chosen cusp parameter. -/
abbrev CuspSeries := LaurentSeries ℚ

/-- The cusp monomial of exponent `n`. -/
abbrev cuspMono (n : ℤ) : CuspSeries := HahnSeries.single n 1

/-- A rational constant as a cusp Laurent series. -/
abbrev cuspConstant (q : ℚ) : CuspSeries := HahnSeries.single 0 q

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

theorem CuspAgree.add {B : ℤ} {P P' Q Q' : CuspSeries}
    (hP : CuspAgree B P P') (hQ : CuspAgree B Q Q') : CuspAgree B (P+Q) (P'+Q') :=
  fun n hn ↦ by rw [HahnSeries.coeff_add,HahnSeries.coeff_add,hP n hn,hQ n hn]

theorem CuspAgree.sum {ι : Type*} (s : Finset ι) {U V : ι → CuspSeries} {B : ℤ}
    (h : ∀ i ∈ s, CuspAgree B (U i) (V i)) : CuspAgree B (∑ i ∈ s, U i) (∑ i ∈ s, V i) := by
  intro n hn
  rw [HahnSeries.coeff_sum,HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi n hn

end DegreeNine
