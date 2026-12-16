module

public import FormalNeighborhoods.DegreeNine.Finite.Polar.Basic
public import FormalNeighborhoods.DegreeNine.Finite.RHS.Algorithm
public import FormalNeighborhoods.DegreeNine.Finite.Step.Basic
public import FormalNeighborhoods.DegreeNine.Finite.Induction

/-!
# Correctness of the finite obstruction right-hand side

The normalized obstruction is a convolution of two finite polar jets.
The coefficient and cutoff identities compare this convolution with the
actual Laurent right-hand side for the selected bracket rows.
-/

public section
noncomputable section
namespace DegreeNine.Finite

private theorem pair_single (m : ℕ) (D : Jet) (k : ℕ) (q : ℤ) (P : Poly) (d : ℤ) :
    (∑ j ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ p ∈ Finset.Icc (-100 : ℤ) 100,
      (D.series j.1 p * (if (k,q) = (j.2,-p) then P.series else 0)).coeff d) =
    if k ≤ m ∧ |q| ≤ 100 then (D.series (m-k) (-q) * P.series).coeff d else 0 := by
  simp only [abs_le]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (m-k,k)
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega))]
    · rw [Finset.sum_eq_single_of_mem (-q) (Finset.mem_Icc.mpr (by omega))]
      · simp
      · intro p _ hp
        simp [show q ≠ -p by omega]
    · rintro ⟨u,v⟩ hj hj'
      have huv : u+v = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
      have hv : k ≠ v := by simp only [ne_eq,Prod.mk.injEq] at hj'; omega
      simp [hv]
  · refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun p hp ↦ ?_
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    have hq := Finset.mem_Icc.mp hp
    rw [ite_eq_right (by simp only [Prod.mk.injEq]; omega),mul_zero,HahnSeries.coeff_zero]

theorem obstructionPoly_coeff (m : ℕ) (D V : Jet) (bound d : ℤ) (hd : d ≤ bound) :
    (obstructionPoly m D V bound).series.coeff d = finiteCuspObstructionCoeff m D.series V.series d := by
  induction V with
  | nil => simp [obstructionPoly,finiteCuspObstructionCoeff]
  | cons t V ih =>
    obtain ⟨⟨k,q⟩,P⟩ := t
    unfold finiteCuspObstructionCoeff at ih ⊢
    simp only [Jet.series_cons,mul_add,HahnSeries.coeff_add,Finset.sum_add_distrib]
    rw [pair_single,← ih]
    simp only [obstructionPoly,List.foldr_cons]
    split
    · rw [Poly.series_add,HahnSeries.coeff_add,Poly.series_mul _ _ bound d hd]
      rfl
    · rw [zero_add]

theorem negateJet_series (U : Jet) (j : ℕ) (p : ℤ) : (negateJet U).series j p = -U.series j p := by
  induction U with
  | nil => simp [negateJet]
  | cons t xs ih =>
    rcases t with ⟨k,P⟩
    rw [negateJet,List.map_cons,Jet.series_cons,Jet.series_cons]
    rw [show (List.map (fun (jp,P) ↦ (jp,P.shift 0 (-1) 1)) xs) = negateJet xs from rfl,ih]
    by_cases h : k = (j,p)
    · rw [ite_eq_left h,ite_eq_left h,Poly.series_shift]
      have he : (HahnSeries.single 0 (-1 : ℚ) : CuspSeries) = -1 := by simp
      rw [show ((-1 : ℤ) : ℚ)/((1 : ℕ) : ℚ) = -1 by norm_num]
      rw [he,neg_one_mul]
      ring
    · simp [h]

private theorem CuspJetLower.sub' {m : ℕ} {D V : ℕ → ℤ → CuspSeries}
    (hD : CuspJetLower m 1215 D) (hV : CuspJetLower m 1215 V) : CuspJetLower m 1215 (D-V) := by
  intro j hj p
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro n hn
  change (D j p-V j p).coeff n = 0
  rw [HahnSeries.coeff_sub,
    HahnSeries.coeff_eq_zero_of_lt_orderTop (hn.trans_le (hD j hj p)),
    HahnSeries.coeff_eq_zero_of_lt_orderTop (hn.trans_le (hV j hj p)),sub_zero]

/-- Periodic finite wall rows give the correct normalized obstruction vector through the test
cutoff. -/
theorem normalizedRHS_correct (W : ℕ → ℤ → Poly)
    (hPeriodic : ∀ j : ℕ, 0 < j → ∀ p : ℤ, W j p = W j (p % (9*(j : ℤ)))) :
    CorrectRHS W (fun m ↦ normalizedRHS m W) := by
  intro m hm hM lower hLower hN R wQ hData p hp
  let _ : NeZero (9*(m-1)) := ⟨by omega⟩
  have hAgree : LowerRowsAgree m W wQ := by
    refine ⟨hData.upperZero,fun j hj hj₀ q ↦ ?_⟩
    have hn : 9*j ≠ 0 := by omega
    let _ : NeZero (9*j) := ⟨hn⟩
    let k := (ZMod.finEquiv (9*j)).symm (q : ZMod (9*j))
    have hk : (k.val : ℤ) = q % (9*(j : ℤ)) := by
      change (((ZMod.finEquiv (9*j)).symm (q : ZMod (9*j))).val : ℤ) = _
      rw [ZMod.finEquiv_symm_val,ZMod.val_intCast]
      push_cast
      rfl
    rw [hPeriodic j hj₀ q,← hk,hData.lowerInt j hj hn q]
    exact ⟨hN j hj k,fun n hn ↦ (hLower j hj k n hn).symm⟩
  let product (a N : ℕ) := step W a N m
  have hStep : WallProductPrecision m wQ product := by
    intro a N hN U V hV hUV
    obtain ⟨hLower,hCut⟩ := step_precision hm hM hAgree a N hN hV (fun j hj q ↦
      (finiteJetCutoff_eq m j).symm ▸ hUV j hj q)
    exact ⟨hLower,fun j hj q ↦ finiteJetCutoff_eq m j ▸ hCut j hj q⟩
  let b := m-1
  let _ : NeZero (9*b) := inferInstanceAs (NeZero (9*(m-1)))
  let i := residueIndexOf (9*1) (cuspRowFirstMode m p.val)
  let k := residueIndexOf (9*b) ((p.val : ℤ)-cuspRowFirstMode m p.val)
  have hi : (i.val : ℤ) = ((p.val/m : ℕ)+1 : ℤ) % 9 := residueIndexOf_val (9*1) _
  have hk : (k.val : ℤ) = ((p.val : ℤ)-((p.val/m : ℕ)+1 : ℤ)) % (9*(b : ℤ)) := by
    have h := residueIndexOf_val (9*b) ((p.val : ℤ)-cuspRowFirstMode m p.val)
    push_cast at h
    simpa only [k,cuspRowFirstMode,Nat.cast_add,Nat.cast_one] using h
  have hg (a : ℕ) (ha : a ≤ m) (i : Fin (9*a)) (n : ℕ) (hn : n ≤ a) :
      GaussianCuspBound 1080 0 a m (cuspPolarSeries 1080 wQ a i n) ∧
      GaussianCuspBound 1080 0 a m (cuspPolarDeck 1080 wQ a i n) :=
    ⟨(hData.gaussian a ha i n hn).2.1,(hData.gaussian a ha i n hn).2.2.1⟩
  have hd (a : ℕ) (ha : a ≤ m) (i : Fin (9*a)) (n : ℕ) (hn : n ≤ a) :
      cuspDeckSeries 1080 a (cuspPolarSeries 1080 wQ a i n) = cuspPolarDeck 1080 wQ a i n :=
    (hData.gaussian a ha i n hn).1
  let U := polar product m 1 i.val
  let V := polar product m b k.val
  let UQ := cuspPolarSeries 1080 wQ 1 i 1
  let Ud := cuspPolarDeck 1080 wQ 1 i 1
  let VQ := cuspPolarSeries 1080 wQ b k b
  obtain ⟨hU,hUd⟩ := polar_precision hm hM (by decide : 0 < 1) (by omega : 1 < m) i hStep
    (hg 1 (by omega) i) (hd 1 (by omega) i)
  obtain ⟨hV,_⟩ := polar_precision hm hM (by omega : 0 < b) (by omega : b < m) k hStep
    (hg b (by omega) k) (hd b (by omega) k)
  let S := cuspWallProduct 1080 wQ 1 m Ud
  let dJet := step W 1 m m U.2 ++ negateJet U.1
  obtain ⟨hSL,hSC⟩ := hStep 1 m le_rfl ((hg 1 (by omega) i 1 le_rfl).2.testLower) hUd
  have hD : CuspJetApprox m m dJet.series (S-UQ) := by
    intro j hj q n hn
    change ((step W 1 m m U.2 ++ negateJet U.1).series j q).coeff n = (S j q-UQ j q).coeff n
    rw [Jet.series_append,negateJet_series,HahnSeries.coeff_add,HahnSeries.coeff_neg,HahnSeries.coeff_sub,
      hSC j hj q n hn,hU j hj q n hn,sub_eq_add_neg]
  have hDL : CuspJetLower m 1215 (S-UQ) := CuspJetLower.sub' hSL ((hg 1 (by omega) i 1 le_rfl).1.testLower)
  have hVL : CuspJetLower m 1215 VQ := (hg b (by omega) k b le_rfl).1.testLower
  have hdJetL := hD.lower hM hDL
  have hVJetL := hV.lower hM hVL
  let γ := cuspRowScaleExponent (matrixRamification m) m p.val
  intro n hn
  have hγ : γ ≤ 120 := cuspRowScaleExponent_test_le hm (matrixRamification_width hm hM) p.val
  have hnγ : n+γ ≤ cutoff m+γ := by omega
  have hCut : n+γ ≤ testJetBudget m-1215*m := by
    unfold testJetBudget cutoff at *
    omega
  have hRow := hData.row_finite hm hM p n hn
  have hTerm (j : ℕ × ℕ) (l : ℤ) : cuspObstructionTerm 1080 wQ p j l = (S-UQ) j.1 l * VQ j.2 (-l) := by
    unfold cuspObstructionTerm cuspStepSeries
    change (cuspWallProduct 1080 wQ 1 m (cuspDeckSeries 1080 1 UQ) j.1 l-UQ j.1 l)*VQ j.2 (-l) = _
    rw [hd 1 (by omega) i 1 le_rfl]
    rfl
  unfold normalizedRHS
  change ((obstructionPoly m _ _ (cutoff m+γ)).shift (-γ) (-1) (cuspRowDifference m p.val)).series.coeff n = _
  rw [← hi,← hk,Poly.series_shift,HahnSeries.coeff_single_mul,sub_neg_eq_add]
  change _ * (obstructionPoly m dJet V.1 (cutoff m+γ)).series.coeff (n+γ) = _
  rw [obstructionPoly_coeff m dJet V.1 _ _ hnγ,
    finiteCuspObstructionCoeff_precision hdJetL hDL hVJetL hVL hD hV hCut,hRow]
  simp only [Int.cast_neg,Int.cast_one,neg_div,one_div,finiteCuspObstructionCoeff,hTerm,γ]

end DegreeNine.Finite
