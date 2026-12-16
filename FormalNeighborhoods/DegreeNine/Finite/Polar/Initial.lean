module

public import FormalNeighborhoods.DegreeNine.Finite.Polar.Algorithm
public import FormalNeighborhoods.DegreeNine.Finite.Polynomial.Series
public import FormalNeighborhoods.DegreeNine.Cusp.Polar.Precision
import FormalNeighborhoods.DegreeNine.Cusp.TestBounds

/-!
# Precision of the initial theta jet

The finite leading row of a polar numerator contains precisely the relevant
theta monomials in the width-1080 cusp coordinate. Replacing a higher row
leaves the other transverse heights unchanged.
-/

public section
noncomputable section
namespace DegreeNine.Finite

theorem finiteJetCutoff_eq (m j : ℕ) : jetCutoff m j = testJetBudget m-1215*j := by
  unfold jetCutoff cutoff testJetBudget
  ring

theorem Jet.series_eq_sum (U : Jet) (j : ℕ) (p : ℤ) :
    U.series j p = (U.map fun x ↦ if x.1 = (j,p) then x.2.series else 0).sum := by
  induction U with
  | nil => simp [Jet.series,Jet.poly]
  | cons x xs ih =>
    change (Jet.poly xs j p).series = _ at ih
    change (if x.1 = (j,p) then x.2.add (Jet.poly xs j p) else Jet.poly xs j p).series = _
    by_cases h : x.1 = (j,p)
    · simp [h,ih]
    · simp [h,ih]

private theorem jet_series_append (U V : Jet) (j : ℕ) (p : ℤ) :
    (U++V).series j p = U.series j p+V.series j p := by
  simp only [Jet.series_eq_sum,List.map_append,List.sum_append]

private theorem Jet.series_filterMap {α : Type*} (xs : List α)
    (F : α → Option ((ℕ × ℤ) × Poly)) (j : ℕ) (p : ℤ) :
    Jet.series (xs.filterMap F) j p =
      (xs.map fun x ↦ match F x with
        | some t => if t.1 = (j,p) then t.2.series else 0
        | none => 0).sum := by
  rw [Jet.series_eq_sum]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases he : F x <;> simp [he,ih]

private theorem band_range (f : ℤ → CuspSeries) (p : ℤ) :
    (∑ k ∈ Finset.range 201, if ((k : ℤ)-100) = p then f ((k : ℤ)-100) else 0) =
      if |p| ≤ 100 then f p else 0 := by
  by_cases hp : |p| ≤ 100
  · rw [ite_eq_left hp]
    have hAbs := abs_le.mp hp
    let k := (p+100).toNat
    have hk : (k : ℤ)-100 = p := by dsimp [k]; omega
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro l _ hl
      simp [show (l : ℤ)-100 ≠ p by omega]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right hp]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have he : (k : ℤ)-100 ≠ p := by
      intro he
      apply hp
      rw [abs_le]
      omega
    simp [he]

theorem thetaJet_series (m a j : ℕ) (i p : ℤ) :
    (thetaJet m a i).series j p =
      if j = 0 ∧ |p| ≤ 100 ∧ p % (9*(a : ℤ)) = i ∧ (1080 : ℤ)*p*p/(18*(a : ℤ)) ≤ jetCutoff m 0
      then cuspMono ((1080 : ℤ)*p*p/(18*(a : ℤ))) else 0 := by
  unfold thetaJet
  rw [Jet.series_filterMap,← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  by_cases hj : j = 0
  · subst j
    let f (q : ℤ) : CuspSeries :=
      if q % (9*(a : ℤ)) = i ∧ (1080 : ℤ)*q*q/(18*(a : ℤ)) ≤ jetCutoff m 0
      then cuspMono ((1080 : ℤ)*q*q/(18*(a : ℤ))) else 0
    have hE : (∑ k ∈ Finset.range 201, (match
        (if ((k : ℤ)-100) % (9*(a : ℤ)) = i ∧ 1080*((k : ℤ)-100)*((k : ℤ)-100)/(18*(a : ℤ)) ≤ jetCutoff m 0
            then some ((0,(k : ℤ)-100), Poly.single (1080*((k : ℤ)-100)*((k : ℤ)-100)/(18*(a : ℤ))) 1)
            else none) with
          | some t => if t.1 = (0,p) then t.2.series else 0
          | none => 0)) = ∑ k ∈ Finset.range 201, if (k : ℤ)-100 = p then f ((k : ℤ)-100) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [f]
      split_ifs <;> simp_all [Poly.series_single,cuspMono]
    rw [hE,band_range]
    by_cases hp : |p| ≤ 100 <;> simp [hp,f]
  · rw [ite_eq_right (not_and_of_not_left _ hj)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    dsimp only
    split_ifs
    · simp [Ne.symm hj]
    · rfl

/-- The initial finite theta jet agrees with the Laurent theta modes through the required test
precision. -/
theorem thetaJet_precision {m a : ℕ} (hm : 2 ≤ m) (hM : m ≤ 5) (ha : 0 < a) (haM : a < m)
    (i : Fin (9*a)) :
    CuspJetApprox m m (thetaJet m a i.val).series (cuspSigmaSeries 1080 a i) := by
  obtain ⟨L,hL⟩ := testWidth_dvd ha (haM.le.trans hM)
  have hLz : (1080 : ℤ) = 18*(a : ℤ)*L := by exact_mod_cast hL
  have hQ : (1080 : ℕ)/(18*a) = L := by
    rw [hL,Nat.mul_div_cancel_left _ (by omega : 0 < 18*a)]
  have he (p : ℤ) : (1080 : ℤ)*p*p/(18*(a : ℤ)) = (L : ℤ)*p^2 := by
    rw [hLz,show (18*(a : ℤ)*L)*p*p = ((L : ℤ)*p^2)*(18*a) by ring,
      Int.mul_ediv_cancel _ (by omega : (18 : ℤ)*a ≠ 0)]
  have hS : GaussianCuspBound 1080 0 a m (cuspSigmaSeries 1080 a i) := by
    intro j hj p
    unfold cuspSigmaSeries
    split_ifs with h
    · obtain ⟨rfl,_⟩ := h
      rw [cuspModeOrder_zero ha hL,hQ]
      change (↑((L : ℤ)*p^2) : WithTop ℤ) ≤ (HahnSeries.single ((L : ℤ)*p^2) (1 : ℚ)).orderTop
      rw [HahnSeries.orderTop_single one_ne_zero]
    · simp
  apply CuspJetApprox.of_mode_window hm hM ha haM le_rfl hS
  · intro j hj p hp
    rw [thetaJet_series,ite_eq_right (by omega : ¬(j = 0 ∧ |p| ≤ 100 ∧ _))]
  · intro j hj p hp d hd
    rw [thetaJet_series,he,cuspSigmaSeries,hQ]
    rw [← finiteJetCutoff_eq] at hd
    by_cases h : j = 0 ∧ p % (9*(a : ℤ)) = i.val
    · obtain ⟨rfl,h⟩ := h
      have h' : p % (↑(9*a : ℕ) : ℤ) = i.val := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using h
      simp only [true_and,hp,h,h']
      by_cases hB : (L : ℤ)*p^2 ≤ jetCutoff m 0
      · simp only [ite_eq_left hB,ite_true]
      · rw [ite_eq_right hB,HahnSeries.coeff_zero]
        symm
        exact HahnSeries.coeff_single_of_ne (by omega : d ≠ (L : ℤ)*p^2)
    · have h' : ¬(j = 0 ∧ |p| ≤ 100 ∧ p % (9*(a : ℤ)) = i.val ∧
          (L : ℤ)*p^2 ≤ jetCutoff m 0) :=
        fun ⟨hj,_,hp,_⟩ ↦ h ⟨hj,hp⟩
      have h'' : ¬(j = 0 ∧ p % (↑(9*a : ℕ) : ℤ) = i.val) := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using h
      rw [ite_eq_right h'',ite_eq_right h']

theorem jetReplace_series (U : Jet) (n : ℕ) (G : ℤ → Poly) (j : ℕ) (p : ℤ) :
    (jetReplace U n G).series j p =
      if j = n then if |p| ≤ 100 then (G p).series else 0 else U.series j p := by
  unfold jetReplace
  rw [jet_series_append,Jet.series_filterMap,← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have hF : Jet.series (U.filter fun x ↦ x.1.1 ≠ n) j p = if j = n then 0 else U.series j p := by
    rw [Jet.series_eq_sum,Jet.series_eq_sum]
    induction U with
    | nil => simp
    | cons x xs ih =>
      simp only [decide_not] at ih
      simp only [List.filter_cons,List.map_cons,List.sum_cons]
      by_cases hj : j = n
      · subst j
        simp only [ite_true] at ih
        by_cases hx : x.1.1 = n
        · simp [hx,ih]
        · have hne : x.1 ≠ (n,p) := fun h ↦ hx (congrArg Prod.fst h)
          simp [hx,hne,ih]
      · simp only [ite_eq_right hj] at ih
        by_cases hx : x.1.1 = n
        · have hne : x.1 ≠ (j,p) := fun h ↦ hj ((congrArg Prod.fst h).symm.trans hx)
          simp [hx,hne,ih,hj]
        · simp [hx,ih,hj]
  have hEmpty {Q : Poly} (h : Q.terms.isEmpty) : Q.series = 0 := by
    have he := List.isEmpty_iff.mp h
    simp [Poly.series,he]
  rw [hF]
  by_cases hj : j = n
  · subst j
    simp only [ite_true,zero_add]
    have hEq : ∀ k : ℕ, (match
        (if (G ((k : ℤ)-100)).terms.isEmpty then none else some ((n,(k : ℤ)-100),G ((k : ℤ)-100))) with
      | some t => if t.1 = (n,p) then t.2.series else 0
      | none => 0) = if (k : ℤ)-100 = p then (G ((k : ℤ)-100)).series else 0 := by
      intro k
      by_cases he : (G ((k : ℤ)-100)).terms.isEmpty
      · rw [ite_eq_left he]
        simp [hEmpty he]
      · rw [ite_eq_right he]
        simp only [Prod.mk.injEq,true_and]
    have hSum := Finset.sum_congr (s₁ := Finset.range 201) rfl (fun k _ ↦ hEq k)
    rw [hSum]
    exact band_range (fun q ↦ (G q).series) p
  · rw [ite_eq_right hj]
    have h0 : (∑ k ∈ Finset.range 201, (match
        (if (G ((k : ℤ)-100)).terms.isEmpty then none else some ((n,(k : ℤ)-100),G ((k : ℤ)-100))) with
      | some t => if t.1 = (j,p) then t.2.series else 0
      | none => 0)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs <;> simp [Ne.symm hj]
    rw [h0,add_zero,ite_eq_right hj]

end DegreeNine.Finite
