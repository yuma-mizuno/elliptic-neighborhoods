module

public import FormalNeighborhoods.DegreeNine.Cusp.Series.Basic
public import FormalNeighborhoods.DegreeNine.Cusp.Mode.Analytic

/-!
# Laurent-series operations on cusp modes

Theta boundary modes and polar numerators are represented by rational
Laurent series indexed by transverse height and elliptic Fourier mode.
Deck transport, pole correction, and wall flows act on these indexed series.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods LaurentDifference Function PowerSeries Filter
open scoped Topology

/-- Formal Laurent series over the rationals in the chosen cusp parameter. -/
abbrev CuspSeries := LaurentSeries ℚ

/-- The cusp monomial of exponent `n`. -/
abbrev cuspMono (n : ℤ) : CuspSeries := HahnSeries.single n 1

/-- A rational constant as a cusp Laurent series. -/
abbrev cuspConstant (q : ℚ) : CuspSeries := HahnSeries.single 0 q

theorem RationalCusp.series_fun_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (h : ∀ i, RationalCusp (F i)) (H : RationalCusp (fun z ↦ ∑ i ∈ s, F i z)) :
    H.series = ∑ i ∈ s, (h i).series := by
  have he : (∑ i ∈ s,F i) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z ↦ ∑ i ∈ s, F i z) :=
    Eventually.of_forall fun z ↦ Finset.sum_apply z s F
  rw [← (RationalCusp.finset_sum s (fun i _ ↦ h i)).series_congr H he,
    RationalCusp.series_finset_sum s (fun i _ ↦ h i)]
  exact Finset.sum_attach s (fun i ↦ (h i).series)

/-- Laurent-series extraction of a jet's individual Fourier modes. -/
def RationalModes.series {U : ℂ → Series} {M : ℕ} (h : RationalModes U M) (j : ℕ) (p : ℤ) : CuspSeries :=
  if hj : j ≤ M then (h j hj p).series else 0

theorem RationalModes.series_of_le {U : ℂ → Series} {M : ℕ} (h : RationalModes U M)
    {j : ℕ} (hj : j ≤ M) (p : ℤ) : h.series j p = (h j hj p).series := by
  rw [RationalModes.series,dite_eq_left hj]

theorem series_cuspSigma {W a L : ℕ} (hW : 0 < W) (hL : W = 18*a*L) (i : Fin (9*a)) (p : ℤ)
    (h : RationalCusp (fun q ↦ TauCeti.twistedFourierCoeff 0 (cuspSigma W a i q) p)) :
    h.series = if p % (↑(9*a : ℕ) : ℤ) = (i.val : ℤ) then cuspMono ((L : ℤ)*p^2) else 0 := by
  by_cases hp : p % (↑(9*a : ℕ) : ℤ) = (i.val : ℤ)
  · rw [ite_eq_left hp]
    change h.series = HahnSeries.single ((L : ℤ)*p^2) 1
    rw [← RationalCusp.series_coordinate_zpow]
    apply h.series_congr
    filter_upwards [eventually_invQParam_positive hW, self_mem_nhdsWithin] with q ht (hq : q ≠ 0)
    rw [cuspSigma_fourier_mode hW hL i p hq ht, ite_eq_left hp]
  · rw [ite_eq_right hp, ← (show (RationalCusp.const 0).series = 0 by rw [RationalCusp.series_const]; simp)]
    apply h.series_congr
    filter_upwards [eventually_invQParam_positive hW, self_mem_nhdsWithin] with q ht (hq : q ≠ 0)
    rw [cuspSigma_fourier_mode hW hL i p hq ht, ite_eq_right hp, Rat.cast_zero]

theorem series_wall_amplitude (W : ℕ) (hW : 0 < W) {w : ℂ → Walls} (s : ℚ) (j : ℕ)
    (hDiv : 0 < j → 18*j ∣ W)
    (h : RationalCusp (fun q ↦ coeff j (wall (Periodic.invQParam W q) (w q) s) 0))
    (hR : RationalCusp (fun q ↦ atIndex (w q j) ⌊s*j⌋)) :
    h.series = if 0 < j ∧ ((↑⌊s*j⌋ : ℚ) = s*j) then
      hR.series * cuspMono (-((W / (18*j) : ℕ) : ℤ)*⌊s*j⌋^2) else 0 := by
  by_cases hS : 0 < j ∧ ((↑⌊s*j⌋ : ℚ) = s*j)
  · obtain ⟨L,hL⟩ := hDiv hS.1
    have hQuot : W / (18*j) = L := by
      rw [hL,Nat.mul_div_cancel_left _ (by omega : 0 < 18*j)]
    rw [ite_eq_left hS,hQuot]
    change h.series = hR.series * HahnSeries.single (-(L : ℤ)*⌊s*j⌋^2) 1
    rw [← RationalCusp.series_coordinate_zpow,← hR.series_mul]
    apply h.series_congr
    filter_upwards [self_mem_nhdsWithin] with q (hq : q ≠ 0)
    exact wall_amplitude_eq_zpow hW hL hq (w q) s hS
  · rw [ite_eq_right hS, ← (show (RationalCusp.const 0).series = 0 by rw [RationalCusp.series_const]; simp)]
    exact h.series_congr _ (Eventually.of_forall fun q ↦ by
      simp only [wall, coeff_mk, ite_eq_right hS, Rat.cast_zero])

theorem series_bareDeckStep {W L a M j : ℕ} (hW : 0 < W) (hL : W = 2*L) (hj : j ≤ M) (p : ℤ)
    {U : ℂ → Series} (hU : RationalModes U M)
    (hE : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Entire (U q) ∧ PeriodicSeries (U q))
    (hD : RationalModes (fun q ↦ bareDeckStep (Periodic.invQParam W q) a (U q)) M) :
    hD.series j p = cuspMono ((L : ℤ)*(2*p+9*((j : ℤ)-a))) * hU.series j (p+9*((j : ℤ)-a)) := by
  rw [hD.series_of_le hj, hU.series_of_le hj]
  change _ = HahnSeries.single ((L : ℤ)*(2*p+9*((j : ℤ)-a))) 1 * _
  rw [← RationalCusp.series_coordinate_zpow, ← RationalCusp.series_mul]
  apply RationalCusp.series_congr
  filter_upwards [hE,eventually_invQParam_positive hW,self_mem_nhdsWithin] with q hE' ht (hq : q ≠ 0)
  exact FourierCoeff_bareDeckStep hW hL a j p hE'.1 hE'.2 ht hq

theorem series_cuspPoleCorrection_zero {W : ℕ} (hW : 0 < W) {R : ℂ → ℂ → ℂ}
    (hE : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Differentiable ℂ (R q) ∧ Periodic (R q) 1)
    (hR : ∀ p : ℤ, RationalCusp (fun q ↦ periodicLaurentCoeff (R q) p))
    (p : ℤ) (hG : RationalCusp (fun q ↦ TauCeti.twistedFourierCoeff 0 (cuspPoleCorrection W 0 R q) p)) :
    hG.series = if p = 0 then 0 else (hR (-p)).series / (1 - cuspMono ((W : ℤ)*p)) := by
  by_cases hp : p = 0
  · rw [ite_eq_left hp, ← (show (RationalCusp.const 0).series = 0 by rw [RationalCusp.series_const]; simp)]
    apply hG.series_congr
    filter_upwards [hE,eventually_invQParam_positive hW] with q hEq ht
    rw [cuspPoleCorrection_nonpos W 0 (by omega) R q, FourierCoeff_laurentSum
      (zero_correction_summable ht (periodicLaurentCoeff_summable hEq.1 hEq.2)), hp]
    simp [zeroLaurentCoeff]
  · rw [ite_eq_right hp]
    let c := RationalCusp.const 1
    let z := RationalCusp.coordinate_zpow ((W : ℤ)*p)
    have hc : c.series = 1 := by rw [RationalCusp.series_const]; rfl
    change hG.series = _ / (1 - HahnSeries.single ((W : ℤ)*p) 1)
    rw [← hc,← RationalCusp.series_coordinate_zpow, ← c.series_sub z,← (hR (-p)).series_div (c.sub z)]
    apply hG.series_congr
    filter_upwards [hE,eventually_invQParam_positive hW,self_mem_nhdsWithin] with q hEq ht (hq : q ≠ 0)
    rw [cuspPoleCorrection_nonpos W 0 (by omega) R q, FourierCoeff_laurentSum
      (zero_correction_summable ht (periodicLaurentCoeff_summable hEq.1 hEq.2)),zeroLaurentCoeff]
    change _ = periodicLaurentCoeff (R q) (-p) / ((1 : ℚ) - q^((W : ℤ)*p))
    rw [Rat.cast_one, ← invQParam_exp_rat W hW hq]
    have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    congr 3
    push_cast
    field_simp

theorem RationalCusp.series_backwardsSum {F : ℤ → ℂ → ℂ} (hF : ∀ i, RationalCusp (F i))
    (p : ℤ) (h : RationalCusp (fun q ↦ backwardsSum (fun j ↦ F j q) p)) :
    h.series = backwardsSum (fun j ↦ (hF j).series) p := by
  cases p with
  | ofNat n =>
    have hS := RationalCusp.finset_sum (Finset.range n) (F := fun i ↦ F (i : ℤ)) (fun i _ ↦ hF i)
    have hEq : -(∑ i ∈ Finset.range n, F (i : ℤ)) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun q ↦ backwardsSum (fun j ↦ F j q) (n : ℤ)) :=
      Eventually.of_forall fun q ↦ by simp only [backwardsSum,Pi.neg_apply,Finset.sum_apply]
    rw [← hS.neg.series_congr h hEq,hS.series_neg]
    have hs : RationalCusp (fun q ↦ ∑ i ∈ Finset.range n, F (i : ℤ) q) :=
      hS.congr (Eventually.of_forall fun q ↦ Finset.sum_apply q (Finset.range n) _)
    rw [hS.series_congr hs (Eventually.of_forall fun q ↦ Finset.sum_apply q (Finset.range n) _),
      RationalCusp.series_fun_sum _ (fun i : ℕ ↦ hF (i : ℤ)) hs]
    rfl
  | negSucc n =>
    let Fs (i : ℕ) := F (-(i : ℤ)-1)
    have hs : RationalCusp (fun q ↦ ∑ i ∈ Finset.range (n+1), Fs i q) := h
    change hs.series = _
    rw [RationalCusp.series_fun_sum (Finset.range (n+1)) (F := Fs) (fun i ↦ hF (-(i : ℤ)-1)) hs]
    rfl

/-- The explicit positive-degree solve is a finite sum in an elliptic
residue class, and the same formula computes its Laurent series. -/
def positiveCuspSeries (k : ℕ) [NeZero k] (L : ℕ) (R : ℤ → CuspSeries) (p : ℤ) : CuspSeries :=
  let e := Int.divModEquiv k
  let w (j : ℤ) := cuspMono ((L : ℤ)*j^2)
  let r (i : Fin k) (j : ℤ) := R (residueIndex k i j) / w (residueIndex k i j)
  w p * backwardsSum (r (e p).2) (e p).1

theorem series_cuspPoleCorrection_pos {W L b : ℕ} [NeZero (9*b)] (hW : 0 < W) (hb : 0 < b)
    (hWL : W = 18*b*L) {R : ℂ → ℂ → ℂ}
    (hE : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Differentiable ℂ (R q) ∧ Periodic (R q) 1)
    (hR : ∀ p : ℤ, RationalCusp (fun q ↦ periodicLaurentCoeff (R q) p))
    (p : ℤ) (hG : RationalCusp (fun q ↦ TauCeti.twistedFourierCoeff 0 (cuspPoleCorrection W b R q) p)) :
    hG.series = positiveCuspSeries (9*b) L (fun j ↦ (hR j).series) (-p) := by
  let k := 9*b
  let e := Int.divModEquiv k
  let r := (e (-p)).2
  let n := (e (-p)).1
  let z (p : ℤ) (q : ℂ) := q^((L : ℤ)*p^2)
  let src (j : ℤ) := residueIndex k r j
  let f (j : ℤ) (q : ℂ) := periodicLaurentCoeff (R q) (src j) / z (src j) q
  have hL : 0 < L := by
    by_contra! h
    have he : L = 0 := by omega
    rw [he,mul_zero] at hWL
    exact hW.ne' hWL
  have hF (j : ℤ) : RationalCusp (f j) := (hR (src j)).div (RationalCusp.coordinate_zpow _)
  have hB : RationalCusp (fun q ↦ backwardsSum (fun j ↦ f j q) n) := by
    cases n with
    | ofNat u =>
      have h := (RationalCusp.finset_sum (Finset.range u) (F := fun j ↦ f (j : ℤ)) (fun j _ ↦ hF j)).neg
      exact h.congr (Eventually.of_forall fun q ↦ by simp only [backwardsSum,Finset.sum_apply,Pi.neg_apply])
    | negSucc u =>
      have h := RationalCusp.finset_sum (Finset.range (u+1)) (F := fun j ↦ f (-(j : ℤ)-1)) (fun j _ ↦ hF _)
      exact h.congr (Eventually.of_forall fun q ↦ by simp only [backwardsSum,Finset.sum_apply])
  have hZ := RationalCusp.coordinate_zpow ((L : ℤ)*(-p)^2)
  have hEq : ((fun q ↦ z (-p) q)*fun q ↦ backwardsSum (fun j ↦ f j q) n) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun q ↦ TauCeti.twistedFourierCoeff 0 (cuspPoleCorrection W b R q) p) := by
    filter_upwards [hE,eventually_invQParam_positive hW,self_mem_nhdsWithin] with q hE' ht (hq : q ≠ 0)
    rw [cuspPoleCorrection_pos W b hb R q, FourierCoeff_laurentSum
      (positive_correction_summable ht hb (periodicLaurentCoeff_summable hE'.1 hE'.2))]
    conv_rhs => rw [show W = 2*9*b*L from hWL, positiveLaurentCoeff]
    simp only [k,gaussianWeight_invQParam 9 b (by omega : 0 < 9*b) L hL hq,Pi.mul_apply,z,n,e,f,src,r]
  rw [← (hZ.mul hB).series_congr hG hEq, hZ.series_mul hB, RationalCusp.series_backwardsSum hF _ hB]
  have hZs : hZ.series = cuspMono ((L : ℤ)*(-p)^2) := RationalCusp.series_coordinate_zpow _
  rw [hZs]
  have hFs (j : ℤ) : (hF j).series = (hR (src j)).series / cuspMono ((L : ℤ)*(src j)^2) := by
    change ((hR (src j)).div (RationalCusp.coordinate_zpow _)).series = _
    rw [(hR (src j)).series_div (RationalCusp.coordinate_zpow _), RationalCusp.series_coordinate_zpow]
  simp only [hFs, positiveCuspSeries, k, e, r, n, src]

/-- The degree-`a` action of one slope on cusp Laurent coefficients of radial and Fourier modes. -/
def wallCuspAction (H : ℕ → CuspSeries) (s : ℚ) (a : ℕ) (C : ℕ → ℤ → CuspSeries) :
    ℕ → ℤ → CuspSeries := fun m p ↦
  ∑ j ∈ Finset.HasAntidiagonal.antidiagonal m,
    let l : ℤ := ⌊s*j.1⌋
    H j.1 * (cuspConstant ((j.1 : ℚ)*((p+l : ℤ) : ℚ)+(l : ℚ)*((j.2 : ℚ)-a)) * C j.2 (p+l))

/-- The exponential action of a single wall in the cusp Laurent coordinates. -/
def wallCuspFlow (H : ℕ → CuspSeries) (s : ℚ) (a : ℕ) (C : ℕ → ℤ → CuspSeries) :
    ℕ → ℤ → CuspSeries := fun j p ↦
  ∑ i ∈ Finset.range (j+1), (cuspConstant (i.factorial : ℚ))⁻¹ * ((wallCuspAction H s a)^[i] C) j p

theorem series_wall_flow {W M : ℕ} (hW : 0 < W) {w : ℂ → Walls} (s : ℚ) (a m : ℕ) (hm : m ≤ M) (p : ℤ)
    {U : ℂ → Series} (hU : RationalModes U M)
    (hE : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Entire (U q) ∧ PeriodicSeries (U q))
    (hw : ∀ j ≤ M, RationalCusp (fun q ↦ coeff j (wall (Periodic.invQParam W q) (w q) s) 0))
    (hF : RationalModes (fun q ↦ flow a (wall (Periodic.invQParam W q) (w q) s) (U q)) M) :
    hF.series m p = wallCuspFlow (fun j ↦ if hj : j ≤ M then (hw j hj).series else 0) s a hU.series m p := by
  let C (q : ℂ) (j : ℕ) (p : ℤ) := TauCeti.twistedFourierCoeff 0 (coeff j (U q)) p
  let A (q : ℂ) := wallModeAction (Periodic.invQParam W q) (w q) s a
  let HC (j : ℕ) := if hj : j ≤ M then (hw j hj).series else 0
  let AC := wallCuspAction HC s a
  have hIter (i j : ℕ) (hj : j ≤ M) (p : ℤ) :
      ∃ h : RationalCusp (fun q ↦ ((A q)^[i] (C q)) j p), h.series = (AC^[i] hU.series) j p := by
    induction i generalizing j p with
    | zero => exact ⟨hU j hj p, (hU.series_of_le hj p).symm⟩
    | succ i ih =>
      let S := Finset.HasAntidiagonal.antidiagonal j
      let F (k : ℕ × ℕ) (q : ℂ) :=
        let l : ℤ := ⌊s*k.1⌋
        let h := coeff k.1 (wall (Periodic.invQParam W q) (w q) s) 0
        h * (((k.1 : ℂ)*((p+l : ℤ) : ℂ)+(l : ℂ)*((k.2 : ℂ)-a)) * ((A q)^[i] (C q)) k.2 (p+l))
      let P (k : ℕ × ℕ) :=
        let l : ℤ := ⌊s*k.1⌋
        HC k.1 * (cuspConstant ((k.1 : ℚ)*((p+l : ℤ) : ℚ)+(l : ℚ)*((k.2 : ℚ)-a)) *
          (AC^[i] hU.series) k.2 (p+l))
      have hTerm (k : ℕ × ℕ) (hk : k ∈ S) : ∃ h : RationalCusp (F k), h.series = P k := by
        have hK := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
        have hk₁ : k.1 ≤ M := by omega
        have hk₂ : k.2 ≤ M := by omega
        let l : ℤ := ⌊s*k.1⌋
        let c : ℚ := (k.1 : ℚ)*((p+l : ℤ) : ℚ)+(l : ℚ)*((k.2 : ℚ)-a)
        obtain ⟨hI,hIQ⟩ := ih k.2 hk₂ (p+l)
        have hProd := (hw k.1 hk₁).mul ((RationalCusp.const c).mul hI)
        have hEq : ((fun q ↦ coeff k.1 (wall (Periodic.invQParam W q) (w q) s) 0) *
            ((fun _ ↦ (c : ℂ)) * fun q ↦ ((A q)^[i] (C q)) k.2 (p+l))) =ᶠ[𝓝[≠] (0 : ℂ)] F k :=
          Eventually.of_forall (fun q ↦ by
            simp only [F,c,l,Pi.mul_apply]
            push_cast
            rfl)
        refine ⟨hProd.congr hEq,?_⟩
        rw [← hProd.series_congr _ hEq, (hw k.1 hk₁).series_mul ((RationalCusp.const c).mul hI),
          (RationalCusp.const c).series_mul hI,RationalCusp.series_const,hIQ]
        simp only [P,HC,dite_eq_left hk₁,c,l]
      choose hR hRP using hTerm
      have hSum := RationalCusp.finset_sum S hR
      have he : (∑ k ∈ S,F k) =ᶠ[𝓝[≠] (0 : ℂ)] (fun q ↦ ((A q)^[i+1] (C q)) j p) :=
        Eventually.of_forall fun q ↦ by simp only [Function.iterate_succ_apply',A,wallModeAction,Finset.sum_apply,S,F]
      refine ⟨hSum.congr he,?_⟩
      rw [← hSum.series_congr _ he,RationalCusp.series_finset_sum S hR]
      rw [Function.iterate_succ_apply']
      change ∑ k ∈ S.attach, (hR k.val k.property).series = ∑ k ∈ S, P k
      rw [← Finset.sum_attach S P]
      exact Finset.sum_congr rfl fun k _ ↦ hRP k.val k.property
  choose hI hIP using hIter
  let T (i : ℕ) (q : ℂ) := (i.factorial : ℂ)⁻¹ * ((A q)^[i] (C q)) m p
  have hT (i : ℕ) : RationalCusp (T i) := by
    apply ((RationalCusp.const (i.factorial : ℚ)).inv.mul (hI i m hm p)).congr
    exact Eventually.of_forall fun q ↦ by simp only [Pi.mul_apply,Pi.inv_apply,Rat.cast_natCast,T]
  have hTP (i : ℕ) : (hT i).series = (cuspConstant (i.factorial : ℚ))⁻¹ * (AC^[i] hU.series) m p := by
    let hi := RationalCusp.const (i.factorial : ℚ)
    have he : ((fun _ : ℂ ↦ ((i.factorial : ℚ) : ℂ))⁻¹ * fun q ↦ ((A q)^[i] (C q)) m p)
        =ᶠ[𝓝[≠] (0 : ℂ)] T i := Eventually.of_forall fun q ↦ by
      simp only [Pi.mul_apply,Pi.inv_apply,Rat.cast_natCast,T]
    rw [← (hi.inv.mul (hI i m hm p)).series_congr (hT i) he, hi.inv.series_mul (hI i m hm p),
      hi.series_inv,RationalCusp.series_const,hIP i m hm p]
  have hSum : RationalCusp (fun q ↦ ∑ i ∈ Finset.range (m+1), T i q) := by
    apply (RationalCusp.finset_sum (Finset.range (m+1)) (fun i _ ↦ hT i)).congr
    exact Eventually.of_forall fun q ↦ Finset.sum_apply q (Finset.range (m+1)) T
  have hEq : (fun q ↦ ∑ i ∈ Finset.range (m+1), T i q) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun q ↦ TauCeti.twistedFourierCoeff 0 (coeff m (flow a (wall (Periodic.invQParam W q) (w q) s) (U q))) p) := by
    filter_upwards [hE,eventually_invQParam_positive hW] with q hE' ht
    exact (FourierCoeff_flow_wall (Periodic.invQParam W q) ht (w q) s a m p hE'.1 hE'.2).symm
  rw [hF.series_of_le hm, ← hSum.series_congr (hF m hm p) hEq,
    RationalCusp.series_fun_sum _ hT hSum]
  simp only [hTP,wallCuspFlow,AC,HC]

/-- The cusp Laurent series of the wall coefficient on a slope, including its negative Gaussian
monomial when the height selects an integral mode. -/
def wallCuspAmplitude (W : ℕ) (w : ℕ → ℤ → CuspSeries) (s : ℚ) (j : ℕ) : CuspSeries :=
  if 0 < j ∧ ((↑⌊s*j⌋ : ℚ) = s*j) then
    w j ⌊s*j⌋ * cuspMono (-((W / (18*j) : ℕ) : ℤ)*⌊s*j⌋^2) else 0

/-- The bare deck action on cusp Laurent coefficients of radial and Fourier modes. -/
def cuspDeckSeries (W a : ℕ) (U : ℕ → ℤ → CuspSeries) (j : ℕ) (p : ℤ) : CuspSeries :=
  cuspMono (((W/2 : ℕ) : ℤ)*(2*p+9*((j : ℤ)-a))) * U j (p+9*((j : ℤ)-a))

/-- The slope-ordered wall actions on cusp Laurent coefficients below the radial cutoff. -/
def cuspWallProduct (W : ℕ) (w : ℕ → ℤ → CuspSeries) (a N : ℕ) (V : ℕ → ℤ → CuspSeries) :
    ℕ → ℤ → CuspSeries :=
  (slopes N).foldr (fun s ↦ wallCuspFlow (wallCuspAmplitude W w s) s a) V

/-- One deck step on cusp Laurent coefficients, including the ordered wall product. -/
def cuspStepSeries (W : ℕ) (w : ℕ → ℤ → CuspSeries) (a N : ℕ) (U : ℕ → ℤ → CuspSeries) :
    ℕ → ℤ → CuspSeries :=
  cuspWallProduct W w a N (cuspDeckSeries W a U)

theorem series_step {W M : ℕ} (hW : 0 < W) (hEven : 2 ∣ W) {w : ℂ → Walls} (a N : ℕ)
    {U : ℂ → Series} (hU : RationalModes U M)
    (hE : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Entire (U q) ∧ PeriodicSeries (U q))
    (hw : ∀ j ≤ M, 0 < j → 18*j ∣ W)
    (hRat : ∀ j ≤ M, ∀ p : ℤ, RationalCusp (fun q ↦ atIndex (w q j) p))
    (hS : RationalModes (fun q ↦ step (Periodic.invQParam W q) (w q) a N (U q)) M)
    {j : ℕ} (hj : j ≤ M) (p : ℤ) :
    hS.series j p =
      cuspStepSeries W (fun j p ↦ if hj : j ≤ M then (hRat j hj p).series else 0) a N hU.series j p := by
  let V (q : ℂ) := bareDeckStep (Periodic.invQParam W q) a (U q)
  let fold (ss : List ℚ) (q : ℂ) := ss.foldr
    (fun s ↦ flow a (wall (Periodic.invQParam W q) (w q) s)) (V q)
  let wQ (j : ℕ) (p : ℤ) := if hj : j ≤ M then (hRat j hj p).series else 0
  let unfoldQ (ss : List ℚ) :=
    ss.foldr (fun s ↦ wallCuspFlow (wallCuspAmplitude W wQ s) s a) (cuspDeckSeries W a hU.series)
  have hRegular (ss : List ℚ) : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Entire (fold ss q) ∧ PeriodicSeries (fold ss q) := by
    induction ss with
    | nil =>
      filter_upwards [hE,eventually_invQParam_positive hW] with q hE' ht
      let d := data (Periodic.invQParam W q) ht
      change Entire (deckNumerator d a (U q)) ∧ PeriodicSeries (poleStandardStep (d := d) (w q) [] a (U q))
      exact ⟨hE'.1.deckNumerator (d := d) a,hE'.2.poleStandardStep (d := d) (w q) [] a⟩
    | cons s ss ih =>
      filter_upwards [ih,eventually_invQParam_positive hW] with q hE' ht
      let τ := Periodic.invQParam W q
      change Entire (flow a (wall τ (w q) s) (fold ss q)) ∧ PeriodicSeries (flow a (wall τ (w q) s) (fold ss q))
      rw [flow_eq, wall_eq τ ht]
      exact ⟨(entire_wall (d := data τ ht) (w q) s).poleFlow hE'.1 a,
        (periodic_wall (d := data τ ht) (w q) s).poleFlow hE'.2 a⟩
  have hEq (ss : List ℚ) : ∃ h : RationalModes (fold ss) M, ∀ j ≤ M, ∀ p, h.series j p = unfoldQ ss j p := by
    induction ss with
    | nil =>
      let hD := hU.deck hW hEven a M hE
      refine ⟨hD,fun j hj p ↦ ?_⟩
      obtain ⟨L,hL⟩ := hEven
      have hWL : W/2 = L := by rw [hL,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      change hD.series j p = cuspDeckSeries W a hU.series j p
      rw [series_bareDeckStep hW hL hj p hU hE hD]
      simp only [cuspDeckSeries,hWL]
    | cons s ss ih =>
      obtain ⟨hP,hPQ⟩ := ih
      have hWall (j : ℕ) (hj : j ≤ M) := rationalCusp_wall_amplitude W hW s j (hw j hj) (hRat j hj _)
      let hF := hP.flow_wall hW s a M (hRegular ss) hWall
      refine ⟨hF,fun j hj p ↦ ?_⟩
      change hF.series j p = wallCuspFlow (wallCuspAmplitude W wQ s) s a (unfoldQ ss) j p
      rw [series_wall_flow hW s a j hj p hP (hRegular ss) hWall hF]
      have hC (r : ℕ) (hr : r ≤ M) :
          (if hr' : r ≤ M then (hWall r hr').series else 0) = wallCuspAmplitude W wQ s r := by
        rw [dite_eq_left hr,series_wall_amplitude W hW s r (hw r hr) (hWall r hr) (hRat r hr _)]
        simp only [wallCuspAmplitude,wQ,dite_eq_left hr]
      let H₁ (r : ℕ) := if hr : r ≤ M then (hWall r hr).series else 0
      let H₂ := wallCuspAmplitude W wQ s
      have hIter (i r : ℕ) (hr : r ≤ M) (p : ℤ) :
          ((wallCuspAction H₁ s a)^[i] hP.series) r p =
          ((wallCuspAction H₂ s a)^[i] (unfoldQ ss)) r p := by
        induction i generalizing r p with
        | zero => exact hPQ r hr p
        | succ i ih =>
          simp only [Function.iterate_succ_apply',wallCuspAction]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hK := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
          have hh : H₁ k.1 = H₂ k.1 := hC k.1 (by omega)
          rw [hh, ih k.2 (by omega)]
      unfold wallCuspFlow
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hIter i j hj p]
  obtain ⟨hF,hFE⟩ := hEq (slopes N)
  exact hFE j hj p

theorem RationalModes.series_sub {M : ℕ} {U V : ℂ → Series} (hU : RationalModes U M) (hV : RationalModes V M)
    (hE : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Entire (U q) ∧ Entire (V q))
    (hS : RationalModes (fun q ↦ U q-V q) M) {j : ℕ} (hj : j ≤ M) (p : ℤ) :
    hS.series j p = hU.series j p - hV.series j p := by
  rw [hS.series_of_le hj,hU.series_of_le hj,hV.series_of_le hj,← (hU j hj p).series_sub (hV j hj p)]
  apply RationalCusp.series_congr
  filter_upwards [hE] with q he
  rw [map_sub,FourierCoeff_sub (he.1.continuous j) (he.2.continuous j)]
  rfl

theorem RationalModes.series_replace {M n : ℕ} {U : ℂ → Series} {G : ℂ → ℂ → ℂ}
    (hU : RationalModes U M) (hG : ∀ p : ℤ, RationalCusp (fun q ↦ TauCeti.twistedFourierCoeff 0 (G q) p))
    (hV : RationalModes (fun q ↦ PowerSeries.mk fun j ↦ if j = n then G q else coeff j (U q)) M)
    {j : ℕ} (hj : j ≤ M) (p : ℤ) :
    hV.series j p = if j = n then (hG p).series else hU.series j p := by
  by_cases hn : j = n
  · rw [hV.series_of_le hj,ite_eq_left hn]
    apply RationalCusp.series_congr
    exact Eventually.of_forall fun q ↦ by simp only [coeff_mk,ite_eq_left hn]
  · rw [hV.series_of_le hj,hU.series_of_le hj,ite_eq_right hn]
    apply RationalCusp.series_congr
    exact Eventually.of_forall fun q ↦ by simp only [coeff_mk,ite_eq_right hn]

/-- The Gaussian cusp monomial of a theta basis mode in radial degree zero and the prescribed
residue class, and zero otherwise. -/
def cuspSigmaSeries (W a : ℕ) (i : Fin (9*a)) (j : ℕ) (p : ℤ) : CuspSeries :=
  if j = 0 ∧ p % (↑(9*a : ℕ) : ℤ) = i.val then cuspMono (((W/(18*a) : ℕ) : ℤ)*p^2) else 0

theorem series_cuspSigma_constant {W a M : ℕ} (hW : 0 < W) (hDiv : 18*a ∣ W) (i : Fin (9*a))
    (hU : RationalModes (fun q ↦ C (cuspSigma W a i q)) M) :
    ∀ j ≤ M, ∀ p : ℤ, hU.series j p = cuspSigmaSeries W a i j p := by
  intro j hj p
  rw [hU.series_of_le hj]
  obtain ⟨L,hL⟩ := hDiv
  cases j with
  | zero =>
    have hQ : W/(18*a) = L := by
      rw [hL,Nat.mul_div_cancel_left _ (by have := i.isLt; omega : 0 < 18*a)]
    simp only [cuspSigmaSeries,true_and,hQ]
    have he : (fun q ↦ TauCeti.twistedFourierCoeff 0 (coeff 0 (C (cuspSigma W a i q))) p) =
        (fun q ↦ TauCeti.twistedFourierCoeff 0 (cuspSigma W a i q) p) := by
      funext q
      rw [coeff_zero_C]
    have hMode := rationalCusp_sigma_mode hW ⟨L,hL⟩ i p
    rw [RationalCusp.series_congr (hU 0 hj p) hMode (Eventually.of_forall (congrFun he)),
      series_cuspSigma hW hL i p hMode]
  | succ j =>
    simp only [cuspSigmaSeries,Nat.succ_ne_zero,false_and,ite_false]
    rw [← (show (RationalCusp.const 0).series = 0 by rw [RationalCusp.series_const]; simp)]
    apply RationalCusp.series_congr
    exact Eventually.of_forall fun q ↦ by
      simp only [coeff_C_of_ne_zero (Nat.succ_ne_zero j),TauCeti.twistedFourierCoeff_eq_integral,
        Pi.zero_apply,mul_zero,intervalIntegral.integral_zero,Rat.cast_zero]

/-- The Laurent coefficients of a pole correction at height `b`, including degree zero. -/
def cuspCorrectionSeries (W b : ℕ) (R : ℤ → CuspSeries) (p : ℤ) : CuspSeries :=
  if hb : 0 < b then
    let _ : NeZero (9*b) := ⟨by omega⟩
    positiveCuspSeries (9*b) (W/(18*b)) (fun j ↦ R (-j)) (-p)
  else if p = 0 then 0 else R p / (1 - cuspMono ((W : ℤ)*p))

theorem series_cuspPoleCorrection {W : ℕ} (hW : 0 < W) (b : ℕ)
    (hDiv : 0 < b → 18*b ∣ W) {R : ℂ → ℂ → ℂ}
    (hE : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Differentiable ℂ (R q) ∧ Periodic (R q) 1)
    (hR : ∀ p : ℤ, RationalCusp (fun q ↦ periodicLaurentCoeff (R q) p))
    (p : ℤ) (hG : RationalCusp (fun q ↦ TauCeti.twistedFourierCoeff 0 (cuspPoleCorrection W b R q) p)) :
    hG.series = cuspCorrectionSeries W b (fun j ↦ (hR (-j)).series) p := by
  by_cases hb : 0 < b
  · let _ : NeZero (9*b) := ⟨by omega⟩
    obtain ⟨L,hL⟩ := hDiv hb
    have hQ : W/(18*b) = L := by rw [hL,Nat.mul_div_cancel_left _ (by omega : 0 < 18*b)]
    rw [cuspCorrectionSeries,dite_eq_left hb,hQ,series_cuspPoleCorrection_pos hW hb hL hE hR p hG]
    simp only [neg_neg]
  · have hb' : b = 0 := by omega
    subst b
    rw [cuspCorrectionSeries,dite_eq_right hb,series_cuspPoleCorrection_zero hW hE hR p hG]

/-- The cusp coefficients of the polar lift of theta generator `i`. -/
def cuspPolarSeries (W : ℕ) (w : ℕ → ℤ → CuspSeries) (a : ℕ) (i : Fin (9*a)) :
    ℕ → ℕ → ℤ → CuspSeries
  | 0 => cuspSigmaSeries W a i
  | n+1 =>
    let U := cuspPolarSeries W w a i n
    let R (p : ℤ) := cuspStepSeries W w a (n+1) U (n+1) p-U (n+1) p
    fun j p ↦ if j = n+1 then cuspCorrectionSeries W (a-(n+1)) R p else U j p

theorem cuspPolarSeries_eq_zero_of_lt (W : ℕ) (w : ℕ → ℤ → CuspSeries) (a : ℕ) (i : Fin (9*a))
    {n j : ℕ} (hj : n < j) (p : ℤ) : cuspPolarSeries W w a i n j p = 0 := by
  induction n with
  | zero => simp [cuspPolarSeries,cuspSigmaSeries,Nat.ne_of_gt hj]
  | succ n ih =>
    simpa only [cuspPolarSeries,ite_eq_right (by omega : j ≠ n+1)] using ih (by omega)

theorem cuspDeckSeries_eq_zero_of_lt (W : ℕ) (w : ℕ → ℤ → CuspSeries) (a : ℕ) (i : Fin (9*a))
    {n j : ℕ} (hj : n < j) (p : ℤ) : cuspDeckSeries W a (cuspPolarSeries W w a i n) j p = 0 := by
  rw [cuspDeckSeries, cuspPolarSeries_eq_zero_of_lt W w a i hj,mul_zero]

/-- The cusp coefficients of the deck-transformed polar lift of theta generator `i`. -/
def cuspPolarDeck (W : ℕ) (w : ℕ → ℤ → CuspSeries) (a : ℕ) (i : Fin (9*a)) :
    ℕ → ℕ → ℤ → CuspSeries
  | 0 => cuspSigmaSeries W a i
  | n+1 =>
    let V := cuspPolarDeck W w a i n
    let R (p : ℤ) := cuspWallProduct W w a (n+1) V (n+1) p
    fun j p ↦ if j = n+1 then cuspCorrectionSeries W (a-(n+1)) R p-R p else V j p

theorem cuspPolarDeck_eq_zero_of_lt (W : ℕ) (w : ℕ → ℤ → CuspSeries) (a : ℕ) (i : Fin (9*a))
    {n j : ℕ} (hj : n < j) (p : ℤ) : cuspPolarDeck W w a i n j p = 0 := by
  induction n with
  | zero => simp [cuspPolarDeck,cuspSigmaSeries,Nat.ne_of_gt hj]
  | succ n ih =>
    simpa only [cuspPolarDeck,ite_eq_right (by omega : j ≠ n+1)] using ih (by omega)

end DegreeNine
