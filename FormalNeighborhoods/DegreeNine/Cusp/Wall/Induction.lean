module

public import FormalNeighborhoods.DegreeNine.Cusp.LowerWalls

/-!
# Rational cusp germs of all wall rows

Obstruction equations propagate rational meromorphy from the lower rows to
the next height. A common width works for every row through a prescribed
height, and the normalized right-hand sides have finite coefficient formulas.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods Function Filter UpperHalfPlane TauCeti.meromorphicGerms
open scoped Topology Matrix

theorem cuspWidth_cast {m W L : ℕ} (hm : 2 ≤ m) (hWL : W = 18*m*(m-1)*L) :
    (W : ℝ) = cuspWidth m L := by
  rw [hWL, cuspWidth]
  push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
  rfl

private theorem cuspRowScale_invQParam {W m L : ℕ} (hW : 0 < W)
    (hm : 2 ≤ m) (hWL : W = 18*m*(m-1)*L) (p : ℕ) {q : ℂ} (hq : q ≠ 0) :
    cuspRowScale (Periodic.invQParam W q) m p =
      (cuspRowDifference m p : ℂ) * q^((L : ℤ)*(cuspRowDifference m p : ℤ)^2) := by
  rw [cuspRowScale, ← invQParam_exp_rat W hW hq]
  congr 2
  have hWLc : (W : ℂ) = 18*(m : ℂ)*((m : ℂ)-1)*(L : ℂ) := by
    rw [hWL]
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    rfl
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have hm₁ : ((m : ℂ)-1) ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ m)]
    exact_mod_cast (by omega : m-1 ≠ 0)
  push_cast
  field_simp [hm₁]
  rw [hWLc]
  ring

private theorem rationalCusp_normalized_of_obstruction {W m L : ℕ}
    (hW : 0 < W) (hm : 2 ≤ m) (hWL : W = 18*m*(m-1)*L)
    {w : ℂ → Walls} {U V : ℂ → Series} (p : Fin (9*m))
    (hR : RationalCusp (fun q ↦ obstruction (Periodic.invQParam W q) (below (w q) m) 1 m (U q) (V q))) :
    RationalCusp (fun q ↦ normalizedCuspObstruction (Periodic.invQParam W q) (w q) p (U q) (V q)) := by
  let e : ℤ := (L : ℤ)*(cuspRowDifference m p.val : ℤ)^2
  have hδ : RationalCusp (fun q : ℂ ↦ (cuspRowDifference m p.val : ℂ) * q^e) := by
    apply ((RationalCusp.const (cuspRowDifference m p.val : ℚ)).mul (RationalCusp.coordinate_zpow e)).congr
    exact Eventually.of_forall fun q ↦ by
      simp only [Rat.cast_natCast, Pi.mul_apply]
  apply (hR.neg.div hδ).congr
  filter_upwards [self_mem_nhdsWithin] with q (hq : q ≠ 0)
  rw [normalizedCuspObstruction, cuspRowScale_invQParam hW hm hWL p.val hq]
  rfl

/-- The integer exponent of the leading Gaussian in the ramified cusp coordinate. -/
def cuspRowScaleExponent (L m p : ℕ) : ℤ := (L : ℤ)*(cuspRowDifference m p : ℤ)^2

theorem series_normalized_obstruction {W m L : ℕ}
    (hW : 0 < W) (hm : 2 ≤ m) (hWL : W = 18*m*(m-1)*L)
    {w : ℂ → Walls} {U V : ℂ → Series} (p : Fin (9*m))
    (hR : RationalCusp (fun q ↦ obstruction (Periodic.invQParam W q) (below (w q) m) 1 m (U q) (V q)))
    (hN : RationalCusp (fun q ↦ normalizedCuspObstruction (Periodic.invQParam W q) (w q) p (U q) (V q)))
    (n : ℤ) :
    hN.series.coeff n = -((cuspRowDifference m p.val : ℚ)⁻¹) * hR.series.coeff (n+cuspRowScaleExponent L m p.val) := by
  let e := cuspRowScaleExponent L m p.val
  let δ : ℚ := cuspRowDifference m p.val
  let hScale := (RationalCusp.const δ).mul (RationalCusp.coordinate_zpow e)
  let h := hR.neg.div hScale
  have he : (-(fun q ↦ obstruction (Periodic.invQParam W q) (below (w q) m) 1 m (U q) (V q)) /
      ((fun _ : ℂ ↦ (δ : ℂ)) * fun q ↦ q^e)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun q ↦ normalizedCuspObstruction (Periodic.invQParam W q) (w q) p (U q) (V q)) := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : q ≠ 0)
    rw [normalizedCuspObstruction,cuspRowScale_invQParam hW hm hWL p.val hq]
    simp only [δ,e,cuspRowScaleExponent,Rat.cast_natCast,Pi.div_apply,Pi.neg_apply,Pi.mul_apply]
  rw [← h.series_congr hN he, hR.neg.series_div hScale, hR.series_neg,
    (RationalCusp.const δ).series_mul (RationalCusp.coordinate_zpow e),
    RationalCusp.series_const,RationalCusp.series_coordinate_zpow,HahnSeries.single_mul_single,
    zero_add,mul_one,div_eq_mul_inv,HahnSeries.inv_single,mul_comm,HahnSeries.coeff_single_mul,
    HahnSeries.coeff_neg, mul_neg,neg_mul,sub_neg_eq_add]
/-- One Laurent summand of the obstruction pairing, indexed by complementary transverse heights
and opposite elliptic modes. -/
def cuspObstructionTerm {m : ℕ} [NeZero (9*(m-1))] (W : ℕ) (w : ℕ → ℤ → CuspSeries)
    (p : Fin (9*m)) (j : ℕ × ℕ) (l : ℤ) : CuspSeries :=
  let i := residueIndexOf (9*1) (cuspRowFirstMode m p.val)
  let k := residueIndexOf (9*(m-1)) ((p.val : ℤ)-cuspRowFirstMode m p.val)
  let U := cuspPolarSeries W w 1 i 1
  let V := cuspPolarSeries W w (m-1) k (m-1)
  (cuspStepSeries W w 1 m U j.1 l-U j.1 l)*V j.2 (-l)

/-- The selected bracket rows propagate rational meromorphy from all
strictly lower wall heights at the same ramified width. -/
theorem rationalCusp_walls_succ_spec {W m L : ℕ} [NeZero (9*m)] [NeZero (9*(m-1))]
    (hW : 0 < W) (hEven : 2 ∣ W) (hm : 2 ≤ m) (hWL : W = 18*m*(m-1)*L)
    (hDiv : ∀ j ≤ m, 0 < j → 18*j ∣ W)
    (hSolves : ∀ τ : ℍ, Solves (τ : ℂ) τ.2 (walls τ))
    (hLower : ∀ j < m, ∀ i : Fin (9*j), RationalCusp (fun q ↦ walls (Periodic.invQParam W q) j i)) :
    ∃ (K : ℕ) (R X : Fin (9*m) → CuspSeries),
      ((∀ j (hj : j < m) (i : Fin (9*j)), 0 ≤ (hLower j hj i).series.orderTop) → K = 0) ∧
      X = (cuspMatrixLaurent L)⁻¹ *ᵥ R ∧
      (∀ p : Fin (9*m), ∃ h : RationalCusp (fun q ↦ walls (Periodic.invQParam W q) m p), h.series = X p) ∧
      ∃ (wQ : ℕ → ℤ → CuspSeries),
        (∀ j (hj : j < m) (i : Fin (9*j)), wQ j i.val = (hLower j hj i).series) ∧
        (∀ j (hj : j < m) (hn : 9*j ≠ 0) (p : ℤ),
          let _ : NeZero (9*j) := ⟨hn⟩
          wQ j p = (hLower j hj ((ZMod.finEquiv (9*j)).symm p)).series) ∧
        (∀ j ≥ m, ∀ p : ℤ, wQ j p = 0) ∧
        (∀ a ≤ m, ∀ i : Fin (9*a), ∀ n ≤ a,
          let U := cuspPolarSeries W wQ a i n
          let V := cuspPolarDeck W wQ a i n
          cuspDeckSeries W a U = V ∧ GaussianCuspBound W K a m U ∧ GaussianCuspBound W K a m V ∧
            ∀ N, GaussianCuspBound W K a m (cuspWallProduct W wQ a N V)) ∧
        ∀ (p : Fin (9*m)) (n : ℤ) (s : Finset ℤ),
          (∀ j : ℕ × ℕ, j ∈ Finset.HasAntidiagonal.antidiagonal m → ∀ l : ℤ,
            cuspModeOrder W K 1 j.1 l+cuspModeOrder W K (m-1) j.2 (-l) ≤
              n+cuspRowScaleExponent L m p.val → l ∈ s) →
          (R p).coeff n = -((cuspRowDifference m p.val : ℚ)⁻¹) *
            ∑ j ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ l ∈ s,
              (cuspObstructionTerm W wQ p j l).coeff (n+cuspRowScaleExponent L m p.val) := by
  let τ := Periodic.invQParam (W : ℝ)
  let w (q : ℂ) := walls (τ q)
  let w₀ (q : ℂ) := below (w q) m
  let i (p : Fin (9*m)) := residueIndexOf (9*1) (cuspRowFirstMode m p.val)
  let j (p : Fin (9*m)) := residueIndexOf (9*(m-1)) ((p.val : ℤ)-cuspRowFirstMode m p.val)
  have hL : 0 < L := by
    by_contra! h
    have hL0 : L = 0 := by omega
    rw [hL0,mul_zero] at hWL
    exact hW.ne' hWL
  obtain ⟨ρ,K,C,hρ₀,hρ,hC,hK,hRat,hA,hBound⟩ := lower_wall_cusp_control m (w := w) hLower
  have hU (p : Fin (9*m)) := exists_sigma_polar_envelope hW hEven hρ₀ hρ (by omega : 1 ≤ m)
    (w := w₀) (i p) hDiv hRat hA C hC hBound
  have hV (p : Fin (9*m)) := exists_sigma_polar_envelope hW hEven hρ₀ hρ (by omega : m-1 ≤ m)
    (w := w₀) (j p) hDiv hRat hA C hC hBound
  choose U rU sU _ _ aU eU dU pU using hU
  choose V rV sV _ _ aV eV _ pV using hV
  have hSU (p : Fin (9*m)) (q : ℂ) (hq : q ∈ cuspDisk ρ) (ht : 0 < (τ q).im) :
      IsPolarRepresentative (τ q) (w₀ q) 1 (cuspRowFirstSection ht p) (U p q) := by
    obtain ⟨hf,hP⟩ := pU p q hq
    convert hP using 1
    apply Subtype.ext
    simp only [cuspSigma, dite_eq_left ht, cuspRowFirstSection, i,τ]
  have hSV (p : Fin (9*m)) (q : ℂ) (hq : q ∈ cuspDisk ρ) (ht : 0 < (τ q).im) :
      IsPolarRepresentative (τ q) (w₀ q) (m-1) (cuspRowSecondSection ht p) (V p q) := by
    obtain ⟨hf,hP⟩ := pV p q hq
    convert hP using 1
    apply Subtype.ext
    simp only [cuspSigma, dite_eq_left ht, cuspRowSecondSection, j,τ]
  let r (q : ℂ) (p : Fin (9*m)) := normalizedCuspObstruction (τ q) (w q) p (U p q) (V p q)
  let wQ (j : ℕ) (p : ℤ) := if hj : j ≤ m then (hRat j hj p).series else 0
  have hRP (p : Fin (9*m)) := rationalCusp_obstruction_of_envelopes hW hEven (by decide : 0 < 1) (by omega : 0 < m-1)
      hρ₀ hρ hDiv hRat hA C hC hBound
      (fun q hq ↦ (regular_iff _).mp (hSU p q hq (invQParam_im_pos_on_disk hW hρ.le hq)).1)
      (fun q hq ↦ (regular_iff _).mp (hSV p q hq (invQParam_im_pos_on_disk hW hρ.le hq)).1)
      (rU p) (rV p) (aU p) (aV p) (eU p) (eV p) (dU p)
  choose hGlobal hCoeff using hRP
  let hR (p : Fin (9*m)) : RationalCusp (fun q ↦ r q p) :=
    rationalCusp_normalized_of_obstruction hW hm hWL p (hGlobal p)
  let R (p : Fin (9*m)) := (hR p).series
  have hRcoeff (p : Fin (9*m)) := series_normalized_obstruction hW hm hWL p (hGlobal p) (hR p)
  have hEq : ∀ᶠ q in 𝓝[≠] (0 : ℂ), cuspMatrix L q *ᵥ w q m = r q := by
    filter_upwards [eventually_cuspDisk hρ₀] with q hq
    have ht := invQParam_im_pos_on_disk hW hρ.le hq
    have hX := cusp_obstruction_system ht (hSolves ⟨τ q,ht⟩) hm hL
      (fun p ↦ hSU p q hq ht) (fun p ↦ hSV p q hq ht)
    change cuspMatrix L (Periodic.qParam (cuspWidth m L) (τ q)) *ᵥ w q m = r q at hX
    rw [← cuspWidth_cast hm hWL, Periodic.qParam_right_inv (by exact_mod_cast hW.ne') hq.2] at hX
    exact hX
  have hD : (cuspMatrix (m := m) L 0).det ≠ 0 := by
    rw [cuspMatrix_zero hm hL, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨hXM,hXP⟩ := rational_laurent_solution (fun p j ↦ (cuspMatrix_analyticAt hm hL p j).1)
    hD (fun p ↦ (hR p).1) hEq (cuspMatrixLaurent L) R (cuspMatrixLaurent_det_ne_zero hm L)
    (cuspMatrix_laurentSeries hm hL) (fun p ↦ (hR p).series_spec (hR p).1)
  refine ⟨K,R,_,hK,rfl,(fun p ↦ ⟨⟨hXM p,_,hXP p⟩,?_⟩),wQ,?_,?_,?_,?_,?_⟩
  · apply RationalCusp.series_eq _ (hXM p)
    exact hXP p
  · intro j hj i
    have he : j ≤ m := hj.le
    simp only [wQ,dite_eq_left he]
    apply RationalCusp.series_congr
    exact Eventually.of_forall fun q ↦ by
      change atIndex (below (w q) m j) (i.val : ℤ) = w q j i
      rw [below,ite_eq_left hj,atIndex_nat_lt _ i.isLt]
  · intro j hj hn p
    let _ : NeZero (9*j) := ⟨hn⟩
    have he : j ≤ m := hj.le
    simp only [wQ,dite_eq_left he]
    apply RationalCusp.series_congr
    exact Eventually.of_forall fun q ↦ by
      change atIndex (below (w q) m j) p = _
      simp only [below,ite_eq_left hj,atIndex,dite_eq_right hn,w,τ]
  · intro j hj p
    by_cases h : j ≤ m
    · simp only [wQ,dite_eq_left h]
      have hZero : (RationalCusp.const 0).series = 0 := by rw [RationalCusp.series_const]; simp
      rw [← hZero]
      exact (hRat j h p).series_congr _ (Eventually.of_forall fun q ↦ by
        change atIndex (below (w q) m j) p = ((0 : ℚ) : ℂ)
        rw [below, ite_eq_right (by omega : ¬ j < m),Rat.cast_zero]
        simp only [atIndex]
        split_ifs <;> simp)
    · simp only [wQ,dite_eq_right h]
  · intro a haM i n hn
    obtain ⟨U,hU,hUQ,hUD,hGB,_⟩ := exists_sigma_polar_envelope hW hEven hρ₀ hρ haM
      (w := w₀) i hDiv hRat hA C hC hBound
    exact ⟨hUD n hn,hGB n hn⟩
  · intro p n S hS
    change (hR p).series.coeff n = _
    rw [hRcoeff p n,hCoeff p _ S hS]
    simp_rw [sU p,sV p]
    rfl

theorem rationalCusp_walls_succ {W m L : ℕ} [NeZero (9*m)] [NeZero (9*(m-1))]
    (hW : 0 < W) (hEven : 2 ∣ W) (hm : 2 ≤ m) (hWL : W = 18*m*(m-1)*L)
    (hDiv : ∀ j ≤ m, 0 < j → 18*j ∣ W)
    (hSolves : ∀ τ : ℍ, Solves (τ : ℂ) τ.2 (walls τ))
    (hLower : ∀ j < m, ∀ i : Fin (9*j), RationalCusp (fun q ↦ walls (Periodic.invQParam W q) j i)) :
    ∀ p : Fin (9*m), RationalCusp (fun q ↦ walls (Periodic.invQParam W q) m p) := by
  obtain ⟨_,_,_,_,_,h,_⟩ := rationalCusp_walls_succ_spec hW hEven hm hWL hDiv hSolves hLower
  exact fun p ↦ (h p).choose

/-- One common integral ramification through a fixed finite height. -/
def commonCuspWidth (M : ℕ) : ℕ := 18*M.factorial

theorem commonCuspWidth_pos (M : ℕ) : 0 < commonCuspWidth M := by
  unfold commonCuspWidth
  positivity

theorem commonCuspWidth_dvd {j M : ℕ} (hj : 0 < j) (hM : j ≤ M) :
    18*j ∣ commonCuspWidth M :=
  Nat.mul_dvd_mul_left 18 (Nat.dvd_factorial hj hM)

theorem commonCuspWidth_pair_dvd {m M : ℕ} (hm : 2 ≤ m) (hM : m ≤ M) :
    18*m*(m-1) ∣ commonCuspWidth M := by
  rw [commonCuspWidth, mul_assoc]
  apply Nat.mul_dvd_mul_left
  refine dvd_trans ?_ (Nat.factorial_dvd_factorial hM)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨n.factorial,?_⟩
  have he : 2+n = n.succ.succ := by omega
  rw [he, Nat.factorial_succ, Nat.factorial_succ]
  exact (Nat.mul_assoc _ _ _).symm

/-- Every wall coordinate through height `M` has a rational Laurent expansion in the common
ramified cusp coordinate. -/
theorem rationalCusp_walls_common (M : ℕ) (hSolves : ∀ τ : ℍ, Solves (τ : ℂ) τ.2 (walls τ)) :
    ∀ m ≤ M, ∀ p : Fin (9*m), RationalCusp (fun q ↦ walls (Periodic.invQParam (commonCuspWidth M) q) m p) := by
  let W := commonCuspWidth M
  have hW : 0 < W := commonCuspWidth_pos M
  have hEven : 2 ∣ W := by
    change 2 ∣ 18*M.factorial
    exact dvd_mul_of_dvd_left (by decide : 2 ∣ 18) _
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmM p
    by_cases hm : 2 ≤ m
    · let _ : NeZero (9*m) := ⟨by omega⟩
      let _ : NeZero (9*(m-1)) := ⟨by omega⟩
      obtain ⟨L,hWL⟩ := commonCuspWidth_pair_dvd hm hmM
      apply rationalCusp_walls_succ hW hEven hm hWL
        (fun j hj hj₀ ↦ commonCuspWidth_dvd hj₀ (hj.trans hmM)) hSolves
      exact fun j hj ↦ ih j hj (hj.le.trans hmM)
    · have h₁ : m = 1 := by have := p.isLt; omega
      subst m
      by_cases hp : 3 ∣ p.val
      · apply (RationalCusp.const 1).congr
        filter_upwards [eventually_invQParam_positive hW] with q ht
        rw [walls, dite_eq_left ht, build, seed, ite_eq_left hp, Rat.cast_one]
      · apply (RationalCusp.const 0).congr
        filter_upwards [eventually_invQParam_positive hW] with q ht
        rw [walls, dite_eq_left ht, build, seed, ite_eq_right hp, Rat.cast_zero]

end DegreeNine
