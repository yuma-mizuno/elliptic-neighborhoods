module

public import FormalNeighborhoods.DegreeNine.Cusp.Polar.Envelope
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Cusp rationality of the polar obstruction

Gaussian envelopes for two polar numerators control their Fourier convolution
and make the Laurent coefficient at each cusp order a finite sum. The
resulting obstruction is a rational cusp germ.
-/

public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods Function PowerSeries Filter
open scoped Topology

private theorem cuspModeOrder_linear {W a : ℕ} (hW : 0 < W) (ha : 0 < a) (K j : ℕ) :
    ∃ B : ℕ, ∀ p : ℤ, (p.natAbs : ℤ) - B ≤ cuspModeOrder W K a j p := by
  let α : ℚ := W/(18*a)
  let r : ℚ := 9*(j : ℚ)/2
  let β : ℚ := (2*α)⁻¹
  let c : ℚ := (W : ℚ)*9*j/8
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 2*α*β = 1 := mul_inv_cancel₀ (by positivity)
  obtain ⟨B,hB⟩ := exists_nat_ge (α*β^2+r+c+(K : ℚ)*j+1)
  refine ⟨B,fun p ↦ ?_⟩
  let x : ℚ := max (|(p : ℚ)|-r) 0
  have hP : |(p : ℚ)| ≤ x+r := by dsimp [x]; linarith [le_max_left (|(p : ℚ)|-r) (0 : ℚ)]
  have hQuad : x ≤ α*x^2+α*β^2 := by
    nlinarith [mul_nonneg hα.le (sq_nonneg (x-β)), congrArg (fun y : ℚ ↦ y*x) hβ]
  have he : (W : ℚ)*modeOrderBound a j p = α*x^2-c := by
    dsimp [modeOrderBound,translatedSquare,α,x,r,c]
    ring
  have hF := Int.lt_floor_add_one ((W : ℚ)*modeOrderBound a j p)
  have hp : (p.natAbs : ℚ) = |(p : ℚ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hL : ((p.natAbs : ℚ)-B) ≤ (⌊(W : ℚ)*modeOrderBound a j p⌋ : ℚ) - (K : ℚ)*j := by
    rw [hp]
    rw [he] at hF ⊢
    linarith
  unfold cuspModeOrder
  exact_mod_cast hL

private theorem summable_natAbs_geometric {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1) (D : ℕ) :
    Summable fun p : ℤ ↦ (1+(p.natAbs : ℝ))^D * ρ^p.natAbs := by
  have hn := summable_pow_mul_geometric_of_norm_lt_one D (r := ρ) (by rwa [Real.norm_eq_abs, abs_of_pos hρ₀])
  have hs : Summable fun n : ℕ ↦ (1+(n : ℝ))^D*ρ^n := by
    have h := ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)^D*ρ^n) 1).mpr hn).mul_left ρ⁻¹
    convert h using 1
    funext n
    simp only [Nat.cast_add, Nat.cast_one, pow_succ' ρ]
    field_simp
    ring
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [Int.natAbs_natCast, Int.natAbs_neg, and_self] using hs

theorem rationalCusp_mode_convolution {W K a b j k : ℕ} (hW : 0 < W) (ha : 0 < a) (hb : 0 < b)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1) {F G : ℂ → ℂ → ℂ}
    (hF : CuspModeEnvelope W K a j ρ F) (hG : CuspModeEnvelope W K b k ρ G)
    (rF : ∀ p : ℤ, RationalCusp (fun q ↦ TauCeti.twistedFourierCoeff 0 (F q) p))
    (rG : ∀ p : ℤ, RationalCusp (fun q ↦ TauCeti.twistedFourierCoeff 0 (G q) p))
    (aF : ∀ p : ℤ, DifferentiableOn ℂ (fun q ↦ TauCeti.twistedFourierCoeff 0 (F q) p) (cuspDisk ρ))
    (aG : ∀ p : ℤ, DifferentiableOn ℂ (fun q ↦ TauCeti.twistedFourierCoeff 0 (G q) p) (cuspDisk ρ)) :
    ∃ h : RationalCusp (fun q ↦ ∑' p : ℤ,
      TauCeti.twistedFourierCoeff 0 (F q) p * TauCeti.twistedFourierCoeff 0 (G q) (-p)),
      ∀ (d : ℤ) (s : Finset ℤ),
        (∀ p : ℤ, cuspModeOrder W K a j p+cuspModeOrder W K b k (-p) ≤ d → p ∈ s) →
        h.series.coeff d = ∑ p ∈ s, ((rF p).series * (rG (-p)).series).coeff d := by
  obtain ⟨C,D,hC,hF⟩ := hF
  obtain ⟨A,E,hA,hG⟩ := hG
  obtain ⟨B₁,hB₁⟩ := cuspModeOrder_linear hW ha K j
  obtain ⟨B₂,hB₂⟩ := cuspModeOrder_linear hW hb K k
  let H (p : ℤ) (q : ℂ) := TauCeti.twistedFourierCoeff 0 (F q) p * TauCeti.twistedFourierCoeff 0 (G q) (-p)
  let e (p : ℤ) := cuspModeOrder W K a j p+cuspModeOrder W K b k (-p)
  let l := -(↑B₁ : ℤ)-B₂
  let M (p : ℤ) := C*A*(1+(p.natAbs : ℝ))^(D+E)
  have he (p : ℤ) : (p.natAbs : ℤ) ≤ e p-l := by
    have h₁ := hB₁ p
    have h₂ := hB₂ (-p)
    rw [Int.natAbs_neg] at h₂
    dsimp [e,l]
    omega
  have hl (p : ℤ) : l ≤ e p := by have := he p; omega
  have hNat (p : ℤ) : p.natAbs ≤ (e p-l).toNat := by
    have h := he p
    omega
  have hNorm (p : ℤ) (q : ℂ) (hq : q ∈ cuspDisk ρ) : ‖q^(-e p)*H p q‖ ≤ M p := by
    have hp : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq.2
    rw [norm_mul, norm_zpow, show ‖H p q‖ =
      ‖TauCeti.twistedFourierCoeff 0 (F q) p‖ * ‖TauCeti.twistedFourierCoeff 0 (G q) (-p)‖ by simp [H]]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (hF q hq p) (hG q hq (-p)) (norm_nonneg _) (by positivity))
      (by positivity)).trans_eq
    rw [Int.natAbs_neg]
    dsimp [M,e]
    rw [pow_add]
    have hq' := zpow_neg_mul_zpow_self (cuspModeOrder W K a j p + cuspModeOrder W K b k (-p)) hp
    rw [zpow_add₀ hp] at hq'
    calc
      _ = C*A*((1+(p.natAbs : ℝ))^D*(1+(p.natAbs : ℝ))^E) *
          (‖q‖^(-(cuspModeOrder W K a j p+cuspModeOrder W K b k (-p))) *
          (‖q‖^cuspModeOrder W K a j p*‖q‖^cuspModeOrder W K b k (-p))) := by ring
      _ = _ := by rw [hq', mul_one]
  have hSum : Summable fun p ↦ M p*ρ^(e p-l).toNat := by
    refine ((summable_natAbs_geometric hρ₀ hρ (D+E)).mul_left (C*A)).of_nonneg_of_le
      (fun p ↦ by dsimp [M]; positivity) (fun p ↦ ?_)
    dsimp [M]
    rw [← mul_assoc]
    have hpow : ρ^(e p-l).toNat ≤ ρ^p.natAbs := by
      conv_lhs => rw [← Nat.sub_add_cancel (hNat p), pow_add]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hρ₀.le hρ.le)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hD (p : ℤ) : DifferentiableOn ℂ (H p) (cuspDisk ρ) := (aF p).mul (aG (-p))
  have hR (p : ℤ) : RationalCusp (H p) := (rF p).mul (rG (-p))
  let t (n : ℕ) := Finset.Icc (-(n : ℤ)) n
  have ht (n : ℕ) (p : ℤ) (hp : (e p-l).toNat ≤ n) : p ∈ t n := by
    have hp' := (hNat p).trans hp
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨h,hP⟩ := rationalCusp_tsum_coeff_of_mode_bounds hρ₀ hD hR e l hl M hNorm hSum t ht
  refine ⟨h,fun d s hs ↦ ?_⟩
  have hMul (p : ℤ) : (hR p).series = (rF p).series*(rG (-p)).series := (rF p).series_mul (rG (-p))
  have hZero (p : ℤ) (hp : d < e p) : ((rF p).series*(rG (-p)).series).coeff d = 0 := by
    rw [← hMul]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((by exact_mod_cast hp : (d : WithTop ℤ) < e p).trans_le
      ((hR p).orderTop_of_mode_bound hρ₀ (M p) (e p) (hD p) (hNorm p)))
  rw [hP]
  by_cases hd : d < l
  · rw [ite_eq_left hd]
    exact (Finset.sum_eq_zero fun p _ ↦ hZero p (hd.trans_le (hl p))).symm
  · rw [ite_eq_right hd]
    simp only [hMul]
    let f (p : ℤ) := ((rF p).series*(rG (-p)).series).coeff d
    have hTs (p : ℤ) (hp : e p ≤ d) : p ∈ t (d-l).toNat := ht _ _ (by omega)
    have hSs (p : ℤ) (hp : e p ≤ d) : p ∈ s := hs p hp
    classical
    calc
      ∑ p ∈ t (d-l).toNat, f p = ∑ p ∈ t (d-l).toNat ∪ s, f p :=
        Finset.sum_subset Finset.subset_union_left (fun p _ hp ↦ hZero p (lt_of_not_ge (fun hp' ↦ hp (hTs p hp'))))
      _ = ∑ p ∈ s, f p :=
        (Finset.sum_subset Finset.subset_union_right (fun p _ hp ↦ hZero p (lt_of_not_ge (fun hp' ↦ hp (hSs p hp'))))).symm

theorem rationalCusp_obstruction_of_envelopes {W K a b m : ℕ} (hW : 0 < W) (hEven : 2 ∣ W)
    (ha : 0 < a) (hb : 0 < b) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1)
    {w : ℂ → Walls} {U V : ℂ → Series}
    (hDiv : ∀ j ≤ m, 0 < j → 18*j ∣ W)
    (hRat : ∀ j ≤ m, ∀ p : ℤ, RationalCusp (fun q ↦ atIndex (w q j) p))
    (hAnalytic : ∀ j ≤ m, ∀ p : ℤ, DifferentiableOn ℂ (fun q ↦ atIndex (w q j) p) (cuspDisk ρ))
    (Cw : ℝ) (hCw : 0 ≤ Cw)
    (hWall : ∀ q ∈ cuspDisk ρ, ∀ j ≤ m, ∀ p : ℤ, ‖atIndex (w q j) p‖ ≤ Cw*‖q‖^(-(K : ℤ)*j))
    (hUE : ∀ q ∈ cuspDisk ρ, Entire (U q) ∧ PeriodicSeries (U q))
    (hVE : ∀ q ∈ cuspDisk ρ, Entire (V q) ∧ PeriodicSeries (V q))
    (rU : RationalModes U m) (rV : RationalModes V m)
    (aU : AnalyticCuspModes ρ U m) (aV : AnalyticCuspModes ρ V m)
    (eU : CuspPoleEnvelope W K a m ρ U) (eV : CuspPoleEnvelope W K b m ρ V)
    (eDeck : CuspPoleEnvelope W K a m ρ (fun q ↦ bareDeckStep (Periodic.invQParam W q) a (U q))) :
    ∃ h : RationalCusp (fun q ↦ obstruction (Periodic.invQParam W q) (w q) a m (U q) (V q)),
      ∀ (d : ℤ) (s : Finset ℤ),
        (∀ (j : ℕ × ℕ), j ∈ Finset.HasAntidiagonal.antidiagonal m → ∀ p : ℤ,
          cuspModeOrder W K a j.1 p+cuspModeOrder W K b j.2 (-p) ≤ d → p ∈ s) →
        h.series.coeff d = ∑ j ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ p ∈ s,
          (((cuspStepSeries W (fun j p ↦ if hj : j ≤ m then (hRat j hj p).series else 0) a m rU.series j.1 p) -
            rU.series j.1 p) * rV.series j.2 (-p)).coeff d := by
  let τ := Periodic.invQParam (W : ℝ)
  let S (q : ℂ) := step (τ q) (w q) a m (U q)
  let F (q : ℂ) := S q-U q
  have hSE (q : ℂ) (hq : q ∈ cuspDisk ρ) : Entire (S q) := by
    change Entire (step (τ q) (w q) a m (U q))
    have ht := invQParam_im_pos_on_disk hW hρ.le hq
    rw [step_eq (τ q) ht]
    exact (hUE q hq).1.poleStandardStep (d := data (τ q) ht) (w q) (slopes m) a
  have hR : RationalModes F m :=
    (rU.step hW hEven a m m ((eventually_cuspDisk hρ₀).mono hUE) hDiv hRat).sub rU
      ((eventually_cuspDisk hρ₀).mono fun q hq ↦ ⟨hSE q hq,(hUE q hq).1⟩)
  have hA : AnalyticCuspModes ρ F m :=
    (aU.step hW hEven hρ.le a m m hUE hDiv hAnalytic).sub aU (fun q hq ↦ ⟨hSE q hq,(hUE q hq).1⟩)
  have hS : CuspPoleEnvelope W K a m ρ S := eDeck.step_of_deck hW hρ.le hUE hDiv Cw hCw hWall m
  let term (j : ℕ × ℕ) (q : ℂ) := ∑' p : ℤ,
    TauCeti.twistedFourierCoeff 0 (coeff j.1 (F q)) p * TauCeti.twistedFourierCoeff 0 (coeff j.2 (V q)) (-p)
  let e (j : ℕ × ℕ) (p : ℤ) := cuspModeOrder W K a j.1 p+cuspModeOrder W K b j.2 (-p)
  let termQ (j : ℕ × ℕ) (p : ℤ) := (cuspStepSeries W
    (fun j p ↦ if hj : j ≤ m then (hRat j hj p).series else 0) a m rU.series j.1 p-rU.series j.1 p) *
    rV.series j.2 (-p)
  have hTerm (j : ℕ × ℕ) (hj : j ∈ Finset.HasAntidiagonal.antidiagonal m) :
      ∃ h : RationalCusp (term j), ∀ (d : ℤ) (s : Finset ℤ), (∀ p : ℤ, e j p ≤ d → p ∈ s) →
        h.series.coeff d = ∑ p ∈ s, (termQ j p).coeff d := by
    have hm := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    have h₁ : j.1 ≤ m := by omega
    have h₂ : j.2 ≤ m := by omega
    have hF : CuspModeEnvelope W K a j.1 ρ (fun q ↦ coeff j.1 (F q)) := by
      simp only [F, map_sub]
      exact (hS.mode h₁).sub (eU.mode h₁) (fun q hq ↦ ⟨(hSE q hq).continuous _, (hUE q hq).1.continuous _⟩)
    obtain ⟨h,hT⟩ := rationalCusp_mode_convolution hW ha hb hρ₀ hρ hF (eV.mode h₂)
      (hR _ h₁) (rV _ h₂) (hA _ h₁) (aV _ h₂)
    refine ⟨h,fun d s hs ↦ ?_⟩
    rw [hT d s hs]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hRS : RationalModes S m := rU.step hW hEven a m m ((eventually_cuspDisk hρ₀).mono hUE) hDiv hRat
    rw [← hR.series_of_le h₁, ← rV.series_of_le h₂,
      RationalModes.series_sub hRS rU ((eventually_cuspDisk hρ₀).mono fun q hq ↦ ⟨hSE q hq,(hUE q hq).1⟩)
        hR h₁ p,
      series_step hW hEven a m rU ((eventually_cuspDisk hρ₀).mono hUE) hDiv hRat hRS h₁ p]
  choose hTermR hTermP using hTerm
  let S₀ := Finset.HasAntidiagonal.antidiagonal m
  have hSum := RationalCusp.finset_sum S₀ hTermR
  have hEq : (∑ j ∈ S₀, term j) =ᶠ[𝓝[≠] (0 : ℂ)] (fun q ↦ obstruction (τ q) (w q) a m (U q) (V q)) := by
    filter_upwards [eventually_cuspDisk hρ₀] with q hq
    simpa only [Finset.sum_apply, term, F, S, S₀] using (obstruction_eq_fourier_convolution
      (invQParam_im_pos_on_disk hW hρ.le hq) (w q) a m (hUE q hq).1 (hUE q hq).2
      (hVE q hq).1 (hVE q hq).2).symm
  refine ⟨hSum.congr hEq,fun d s hs ↦ ?_⟩
  rw [← hSum.series_congr _ hEq,RationalCusp.series_finset_sum S₀ hTermR,HahnSeries.coeff_sum]
  change ∑ j ∈ S₀.attach, (hTermR j.val j.property).series.coeff d = ∑ j ∈ S₀, ∑ p ∈ s, (termQ j p).coeff d
  rw [← Finset.sum_attach S₀ (fun j ↦ ∑ p ∈ s, (termQ j p).coeff d)]
  exact Finset.sum_congr rfl fun j _ ↦ hTermP j.val j.property d s (hs j.val j.property)

end DegreeNine
