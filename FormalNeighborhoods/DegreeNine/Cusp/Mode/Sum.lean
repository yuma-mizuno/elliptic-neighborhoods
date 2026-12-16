module

public import FormalNeighborhoods.DegreeNine.Cusp.Correction.Basic
import FormalNeighborhoods.Analysis.NormalTaylorSum
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Rational Laurent expansions of infinite mode sums

A normally convergent mode sum with growing lower orders has a rational
Laurent expansion when its summands do. Only finitely many modes contribute
to any fixed cusp coefficient.
-/

public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods (rationalLaurent rationalLaurent_coeff)

open Filter PowerSeries TauCeti.meromorphicGerms
open scoped Topology

private theorem RationalCusp.taylorSeries_exists {f : ℂ → ℂ} (h : RationalCusp f)
    (hf : AnalyticAt ℂ f 0) : ∃ P : PowerSeries ℚ,
    TauCeti.taylorSeries f 0 = PowerSeries.map (algebraMap ℚ ℂ) P := by
  obtain ⟨_, Q, hQ⟩ := h
  refine ⟨PowerSeries.mk fun n ↦ Q.coeff n, ?_⟩
  rw [laurentSeries_mk_of_analyticAt hf] at hQ
  apply PowerSeries.ext
  intro n
  rw [coeff_map, coeff_mk]
  change _ = (Q.coeff (n : ℤ) : ℂ)
  rw [← rationalLaurent_coeff, ← hQ, HahnSeries.ofPowerSeries_apply_coeff]

private theorem rationalCusp_of_taylorSeries {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {P : PowerSeries ℚ} (hP : TauCeti.taylorSeries f 0 = PowerSeries.map (algebraMap ℚ ℂ) P) :
    RationalCusp f := by
  refine ⟨hf.meromorphicAt, HahnSeries.ofPowerSeries ℤ ℚ P, ?_⟩
  rw [laurentSeries_mk_of_analyticAt hf, hP]
  simp only [rationalLaurent, HahnSeries.mapRingHom_apply]
  exact (HahnSeries.map_ofPowerSeries (Γ := ℤ) (algebraMap ℚ ℂ) P).symm

/-- Local normal convergence turns termwise rational Taylor series with
increasing order into the rational Taylor series of the mode sum. -/
theorem rationalCusp_tsum_of_nat_shift {ι : Type*} {S : Set ℂ} (hS : IsOpen S) (h0 : 0 ∈ S)
    {F : ι → ℂ → ℂ} (hF : ∀ i, AnalyticOnNhd ℂ (F i) S) (hR : ∀ i, RationalCusp (F i))
    (e : ι → ℕ) {u : ι → ℝ} (hu : Summable u)
    (hb : ∀ i z, z ∈ S → ‖z‖^(e i) * ‖F i z‖ ≤ u i)
    (s : ℕ → Finset ι) (hs : ∀ n i, e i ≤ n → i ∈ s n) :
    RationalCusp (fun z ↦ ∑' i, z^(e i) * F i z) := by
  choose P hP using fun i ↦ (hR i).taylorSeries_exists (hF i 0 h0)
  let G (i : ι) (z : ℂ) := z^(e i)*F i z
  let Q (i : ι) := (PowerSeries.X : PowerSeries ℚ)^(e i)*P i
  have hG (i : ι) : AnalyticOnNhd ℂ (G i) S :=
    fun z hz ↦ (analyticAt_id.pow _).mul (hF i z hz)
  have hQ (i : ι) : TauCeti.taylorSeries (G i) 0 = PowerSeries.map (algebraMap ℚ ℂ) (Q i) := by
    change TauCeti.taylorSeries ((fun z : ℂ ↦ z^(e i)) * F i) 0 = _
    have hPow : AnalyticAt ℂ (fun z : ℂ ↦ z^(e i)) 0 := analyticAt_id.pow _
    rw [TauCeti.taylorSeries_mul hPow (hF i 0 h0),
      TauCeti.taylorSeries_pow_id, hP]
    simp [Q]
  have hcut (n : ℕ) (i : ι) (hi : i ∉ s n) : coeff n (Q i) = 0 := by
    have hlt : n < e i := lt_of_not_ge (fun h ↦ hi (hs n i h))
    change coeff n (PowerSeries.X^(e i)*P i) = 0
    rw [coeff_X_pow_mul']
    simp [hlt]
  have hB (i : ι) (z : ℂ) (hz : z ∈ S) : ‖G i z‖ ≤ u i := by
    simp only [G, norm_mul, norm_pow]
    exact hb i z hz
  obtain ⟨hA, hT⟩ := FormalNeighborhoods.rational_taylorSeries_tsum hS h0 hu hG hB hQ s hcut
  exact rationalCusp_of_taylorSeries hA hT

/-- The same normal-sum criterion after factoring out a common Laurent
power, including finitely many negative coefficients. -/
theorem rationalCusp_tsum_of_int_shift {ι : Type*} {S : Set ℂ} (hS : IsOpen S) (h0 : 0 ∈ S)
    {F : ι → ℂ → ℂ} (hF : ∀ i, AnalyticOnNhd ℂ (F i) S) (hR : ∀ i, RationalCusp (F i))
    (e : ι → ℤ) (l : ℤ) (hl : ∀ i, l ≤ e i) {u : ι → ℝ} (hu : Summable u)
    (hb : ∀ i z, z ∈ S → ‖z‖^(e i-l).toNat * ‖F i z‖ ≤ u i)
    (s : ℕ → Finset ι) (hs : ∀ n i, (e i-l).toNat ≤ n → i ∈ s n) :
    RationalCusp (fun z ↦ ∑' i, z^(e i) * F i z) := by
  have hSum := rationalCusp_tsum_of_nat_shift hS h0 hF hR (fun i ↦ (e i-l).toNat) hu hb s hs
  apply ((RationalCusp.coordinate_zpow l).mul hSum).congr
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  rw [Pi.mul_apply, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz,
    Int.toNat_of_nonneg (sub_nonneg.mpr (hl i))]
  congr 2
  omega

/-- A summable majorant for the normalized punctured-disk modes suffices to add
their rational Laurent series. The finite index sets bound the support of
each coefficient of the sum. -/
theorem rationalCusp_tsum_of_mode_bounds {ι : Type*} {ρ : ℝ} (hρ : 0 < ρ)
    {F : ι → ℂ → ℂ} (hDiff : ∀ i, DifferentiableOn ℂ (F i) (Metric.ball 0 ρ \ {0}))
    (hR : ∀ i, RationalCusp (F i)) (e : ι → ℤ) (l : ℤ) (hl : ∀ i, l ≤ e i)
    (M : ι → ℝ)
    (hb : ∀ i z, z ∈ Metric.ball 0 ρ \ {0} → ‖z^(-e i) * F i z‖ ≤ M i)
    (hu : Summable fun i ↦ M i * ρ^(e i-l).toNat)
    (s : ℕ → Finset ι) (hs : ∀ n i, (e i-l).toNat ≤ n → i ∈ s n) :
    RationalCusp (fun z ↦ ∑' i, F i z) := by
  let S := Metric.ball (0 : ℂ) ρ
  let H (i : ι) (z : ℂ) := z^(-e i)*F i z
  let G (i : ι) := Function.update (H i) 0 (limUnder (𝓝[≠] (0 : ℂ)) (H i))
  have hS : IsOpen S := Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ S := Metric.mem_ball_self hρ
  have hEq (i : ι) {z : ℂ} (hz : z ≠ 0) : G i z = H i z := Function.update_of_ne hz _ _
  have hGd (i : ι) : DifferentiableOn ℂ (G i) S := by
    have hId : DifferentiableOn ℂ (fun z : ℂ ↦ z) (S \ {0}) := differentiableOn_id
    have hd : DifferentiableOn ℂ (H i) (S \ {0}) :=
      (hId.zpow (Or.inl fun z hz ↦ hz.2)).mul (hDiff i)
    exact Complex.differentiableOn_update_limUnder_of_bddAbove (hS.mem_nhds h0) hd
      ⟨M i, fun y ⟨z, hz, he⟩ ↦ he ▸ hb i z hz⟩
  have hGb (i : ι) (z : ℂ) (hz : z ∈ S) : ‖G i z‖ ≤ M i := by
    by_cases hz0 : z = 0
    · subst z
      have hN : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ S \ {0} := by
        have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ S := hS.mem_nhds h0
        filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h1 h2
        exact ⟨h1,h2⟩
      have hT : Tendsto (G i) (𝓝[≠] (0 : ℂ)) (𝓝 (G i 0)) :=
        ((hGd i).differentiableAt (hS.mem_nhds h0)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hT.norm (hN.mono fun z hz ↦ ?_)
      rw [hEq i hz.2]
      exact hb i z hz
    · rw [hEq i hz0]
      exact hb i z ⟨hz,hz0⟩
  have hGR (i : ι) : RationalCusp (G i) := by
    apply ((RationalCusp.coordinate_zpow (-e i)).mul (hR i)).congr
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    exact (hEq i hz).symm
  have hGb' (i : ι) (z : ℂ) (hz : z ∈ S) :
      ‖z‖^(e i-l).toNat * ‖G i z‖ ≤ M i * ρ^(e i-l).toNat := by
    rw [mul_comm (M i)]
    have hs : ‖z‖ ≤ ρ := by
      change z ∈ Metric.ball (0 : ℂ) ρ at hz
      exact (by simpa only [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < ρ).le
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs _) (hGb i z hz) (norm_nonneg _) (by positivity)
  have hNorm := rationalCusp_tsum_of_int_shift hS h0
    (fun i z hz ↦ (hGd i).analyticAt (hS.mem_nhds hz)) hGR e l hl hu hGb' s hs
  apply hNorm.congr
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  refine tsum_congr fun i ↦ ?_
  rw [hEq i hz]
  change z^(e i)*(z^(-e i)*F i z) = _
  rw [← mul_assoc, ← zpow_add₀ hz, add_neg_cancel, zpow_zero, one_mul]

end DegreeNine
