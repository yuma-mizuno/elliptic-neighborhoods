module

public import FormalNeighborhoods.DegreeNine.Cusp.Series.Basic
import FormalNeighborhoods.Analysis.NormalTaylorSum
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Coefficients and orders of normally convergent cusp sums

Order bounds on individual modes determine the lower order of their sum.
They also give a finite expression for each Laurent coefficient of the sum.
-/

public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods (rationalLaurent rationalLaurent_coeff)

open Filter Function PowerSeries TauCeti.meromorphicGerms
open scoped Topology

private theorem bounded_normalized_extension {ρ : ℝ} (hρ : 0 < ρ) (M : ℝ)
    {H : ℂ → ℂ} (hD : DifferentiableOn ℂ H (Metric.ball 0 ρ \ {0}))
    (hB : ∀ z ∈ Metric.ball 0 ρ \ {0}, ‖H z‖ ≤ M) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 ρ) ∧
      (∀ z ≠ 0, G z = H z) ∧ (∀ z ∈ Metric.ball 0 ρ, ‖G z‖ ≤ M) := by
  let G := Function.update H 0 (limUnder (𝓝[≠] (0 : ℂ)) H)
  have hN : Metric.ball (0 : ℂ) ρ ∈ 𝓝 0 := Metric.ball_mem_nhds _ hρ
  have hD' : DifferentiableOn ℂ G (Metric.ball 0 ρ) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove hN hD
      ⟨M, fun y ⟨z,hz,he⟩ ↦ he ▸ hB z hz⟩
  have hEq (z : ℂ) (hz : z ≠ 0) : G z = H z := Function.update_of_ne hz _ _
  refine ⟨G,fun z hz ↦ hD'.analyticAt (Metric.isOpen_ball.mem_nhds hz), hEq,fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst z
    have ht : Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 (G 0)) :=
      (hD'.differentiableAt hN).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht.norm
    have hMem : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 ρ := hN
    filter_upwards [hMem.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hq (h₀ : z ≠ 0)
    exact (hEq z h₀).symm ▸ hB z ⟨hq,h₀⟩
  · exact (hEq z hz0).symm ▸ hB z ⟨hz,hz0⟩

/-- A normally summable family with increasing Laurent orders has exactly the
finite sums of its Laurent coefficients prescribed by the order cutoffs. -/
theorem rationalCusp_tsum_coeff_of_mode_bounds {ι : Type*} {ρ : ℝ} (hρ : 0 < ρ)
    {F : ι → ℂ → ℂ} (hDiff : ∀ i, DifferentiableOn ℂ (F i) (Metric.ball 0 ρ \ {0}))
    (hR : ∀ i, RationalCusp (F i)) (e : ι → ℤ) (l : ℤ) (hl : ∀ i, l ≤ e i)
    (M : ι → ℝ)
    (hb : ∀ i z, z ∈ Metric.ball 0 ρ \ {0} → ‖z^(-e i) * F i z‖ ≤ M i)
    (hu : Summable fun i ↦ M i * ρ^(e i-l).toNat)
    (s : ℕ → Finset ι) (hs : ∀ n i, (e i-l).toNat ≤ n → i ∈ s n) :
    ∃ h : RationalCusp (fun z ↦ ∑' i, F i z), ∀ d : ℤ,
      h.series.coeff d = if d < l then 0 else ∑ i ∈ s (d-l).toNat, (hR i).series.coeff d := by
  let S := Metric.ball (0 : ℂ) ρ
  let H (i : ι) (z : ℂ) := z^(-e i)*F i z
  have hH (i : ι) : DifferentiableOn ℂ (H i) (S \ {0}) :=
    ((differentiableOn_id (𝕜 := ℂ) (s := S \ {0})).zpow (Or.inl fun z hz ↦ hz.2)).mul (hDiff i)
  choose G hGA hGe hGb using fun i ↦ bounded_normalized_extension hρ (M i) (hH i) (hb i)
  let J (i : ι) (z : ℂ) := z^(e i-l).toNat * G i z
  have hJA (i : ι) : AnalyticOnNhd ℂ (J i) S :=
    fun z hz ↦ (analyticAt_id.pow _).mul (hGA i z hz)
  have hJb (i : ι) (z : ℂ) (hz : z ∈ S) : ‖J i z‖ ≤ M i * ρ ^ (e i-l).toNat := by
    change z ∈ Metric.ball 0 ρ at hz
    have hz' : ‖z‖ ≤ ρ := (by simpa only [Metric.mem_ball,dist_zero_right] using hz : ‖z‖ < ρ).le
    change ‖z^(e i-l).toNat * G i z‖ ≤ _
    rw [norm_mul,norm_pow,mul_comm (M i)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz' _) (hGb i z hz) (norm_nonneg _) (by positivity)
  have hGR (i : ι) : RationalCusp (G i) := by
    apply ((RationalCusp.coordinate_zpow (-e i)).mul (hR i)).congr
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    exact (hGe i z hz).symm
  have hJr (i : ι) : RationalCusp (J i) := by
    have hPow (z : ℂ) : z^(e i-l).toNat = z^((e i-l).toNat : ℤ) := (zpow_natCast ..).symm
    apply ((RationalCusp.coordinate_zpow ((e i-l).toNat : ℤ)).mul (hGR i)).congr
    exact Eventually.of_forall fun z ↦ by simp only [J, hPow, Pi.mul_apply]
  have hJrs (i : ι) : (hJr i).series = HahnSeries.single (-l) 1 * (hR i).series := by
    have hEq : (fun z : ℂ ↦ z^(-l))*F i =ᶠ[𝓝[≠] (0 : ℂ)] J i := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      change z^(-l)*F i z = z^(e i-l).toNat*G i z
      rw [hGe i z hz]
      change z^(-l)*F i z = z^(e i-l).toNat*(z^(-e i)*F i z)
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz, Int.toNat_of_nonneg (sub_nonneg.mpr (hl i))]
      congr 2
      omega
    rw [← ((RationalCusp.coordinate_zpow (-l)).mul (hR i)).series_congr (hJr i) hEq,
      RationalCusp.series_mul (RationalCusp.coordinate_zpow (-l)) (hR i), RationalCusp.series_coordinate_zpow]
  have hGlo (i : ι) : (0 : WithTop ℤ) ≤ (hGR i).series.orderTop := by
    have hAna := hGA i 0 (Metric.mem_ball_self hρ)
    have hG := (hGR i).series_spec hAna.meromorphicAt
    rw [laurentSeries_mk_of_analyticAt hAna] at hG
    apply HahnSeries.le_orderTop_iff_forall.mpr
    intro n hn
    have hL := congrArg (fun x : LaurentSeries ℂ ↦ x.coeff n) hG
    change ((TauCeti.taylorSeries (G i) 0 : LaurentSeries ℂ)).coeff n = _ at hL
    rw [PowerSeries.coeff_coe, ite_eq_left (by exact_mod_cast hn), rationalLaurent_coeff] at hL
    exact_mod_cast hL.symm
  have hJlo (i : ι) : ((e i-l : ℤ) : WithTop ℤ) ≤ (hJr i).series.orderTop := by
    have heq : (hJr i).series =
        HahnSeries.single ((e i-l).toNat : ℤ) 1 * (hGR i).series := by
      have h := (RationalCusp.coordinate_zpow ((e i-l).toNat : ℤ)).mul (hGR i)
      have hh := h.series_congr (hJr i) (Eventually.of_forall fun z ↦ by simp only [J,Pi.mul_apply,zpow_natCast])
      rw [← hh, RationalCusp.series_mul (RationalCusp.coordinate_zpow _) (hGR i), RationalCusp.series_coordinate_zpow]
    rw [heq]
    exact (by simpa [Int.toNat_of_nonneg (sub_nonneg.mpr (hl i))] using
      (add_le_add (show (((e i-l).toNat : ℤ) : WithTop ℤ) ≤ (HahnSeries.single ((e i-l).toNat : ℤ) (1 : ℚ)).orderTop by
        rw [HahnSeries.orderTop_single one_ne_zero]) (hGlo i)).trans HahnSeries.orderTop_add_le_mul)
  let Q (i : ι) := PowerSeries.mk fun n ↦ (hJr i).series.coeff n
  have hQ (i : ι) : TauCeti.taylorSeries (J i) 0 = PowerSeries.map (algebraMap ℚ ℂ) (Q i) := by
    have hE := (hJr i).series_spec (hJA i 0 (Metric.mem_ball_self hρ)).meromorphicAt
    rw [laurentSeries_mk_of_analyticAt (hJA i 0 (Metric.mem_ball_self hρ))] at hE
    apply PowerSeries.ext
    intro n
    rw [coeff_map,coeff_mk]
    change _ = ((hJr i).series.coeff (n : ℤ) : ℂ)
    rw [← rationalLaurent_coeff,← hE,HahnSeries.ofPowerSeries_apply_coeff]
  have hCut (n : ℕ) (i : ι) (hi : i ∉ s n) : coeff n (Q i) = 0 := by
    have he : n < (e i-l).toNat := lt_of_not_ge (fun he ↦ hi (hs n i he))
    have he' : (n : ℤ) < e i-l := by omega
    exact (coeff_mk _ _).trans (HahnSeries.coeff_eq_zero_of_lt_orderTop ((by exact_mod_cast he' : ((n : ℤ) : WithTop ℤ) < _) |>.trans_le (hJlo i)))
  obtain ⟨hAN,hTS⟩ := FormalNeighborhoods.rational_taylorSeries_tsum
    Metric.isOpen_ball (Metric.mem_ball_self hρ) hu hJA hJb hQ s hCut
  let T : PowerSeries ℚ := PowerSeries.mk fun n ↦ ∑ i ∈ s n, coeff n (Q i)
  have hT : RationalCusp (fun z ↦ ∑' i, J i z) := by
    refine ⟨hAN.meromorphicAt,HahnSeries.ofPowerSeries ℤ ℚ T,?_⟩
    rw [laurentSeries_mk_of_analyticAt hAN,hTS]
    simpa only [rationalLaurent,HahnSeries.mapRingHom_apply,T] using
      (HahnSeries.map_ofPowerSeries (Γ := ℤ) (algebraMap ℚ ℂ) T).symm
  have hTr : hT.series = HahnSeries.ofPowerSeries ℤ ℚ T := by
    apply hT.series_eq hAN.meromorphicAt
    rw [laurentSeries_mk_of_analyticAt hAN,hTS]
    simpa only [rationalLaurent,HahnSeries.mapRingHom_apply,T] using
      (HahnSeries.map_ofPowerSeries (Γ := ℤ) (algebraMap ℚ ℂ) T).symm
  have hEq : (fun z : ℂ ↦ z^l)*(fun z ↦ ∑' i, J i z) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z ↦ ∑' i, F i z) := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    rw [Pi.mul_apply, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    change z^l*(z^(e i-l).toNat*G i z) = F i z
    rw [hGe i z hz]
    change z^l*(z^(e i-l).toNat*(z^(-e i)*F i z)) = F i z
    rw [← zpow_natCast, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hz, ← zpow_add₀ hz,
      Int.toNat_of_nonneg (sub_nonneg.mpr (hl i))]
    rw [show l+(e i-l)+(-e i) = 0 by omega, zpow_zero, one_mul]
  let h := ((RationalCusp.coordinate_zpow l).mul hT).congr hEq
  refine ⟨h,fun d ↦ ?_⟩
  rw [← ((RationalCusp.coordinate_zpow l).mul hT).series_congr h hEq,
    RationalCusp.series_mul (RationalCusp.coordinate_zpow l) hT, RationalCusp.series_coordinate_zpow,
    hTr, HahnSeries.coeff_single_mul, one_mul]
  change ((T : LaurentSeries ℚ)).coeff (d-l) = _
  rw [PowerSeries.coeff_coe]
  by_cases hd : d-l < 0
  · have hn : d < l := by omega
    rw [ite_eq_left hd, ite_eq_left hn]
  · have hn : ¬d < l := by omega
    rw [ite_eq_right hd, ite_eq_right hn]
    have hdn : (d-l).natAbs = (d-l).toNat := by omega
    rw [hdn, coeff_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show coeff (d-l).toNat (Q i) = (hJr i).series.coeff ((d-l).toNat : ℤ) from coeff_mk _ _,
      hJrs, HahnSeries.coeff_single_mul, one_mul, Int.toNat_of_nonneg (by omega)]
    congr 1
    omega

/-- A bound after removing the indicated Laurent monomial excludes all lower
coefficients. -/
theorem RationalCusp.orderTop_of_mode_bound {ρ : ℝ} (hρ : 0 < ρ) (M : ℝ) (e : ℤ)
    {F : ℂ → ℂ} (hF : RationalCusp F) (hD : DifferentiableOn ℂ F (Metric.ball 0 ρ \ {0}))
    (hB : ∀ z ∈ Metric.ball 0 ρ \ {0}, ‖z^(-e)*F z‖ ≤ M) :
    (e : WithTop ℤ) ≤ hF.series.orderTop := by
  let H (z : ℂ) := z^(-e)*F z
  have hHd : DifferentiableOn ℂ H (Metric.ball 0 ρ \ {0}) :=
    ((differentiableOn_id (𝕜 := ℂ) (s := Metric.ball 0 ρ \ {0})).zpow (Or.inl fun z hz ↦ hz.2)).mul hD
  obtain ⟨G,hGA,hGe,hGb⟩ := bounded_normalized_extension hρ M hHd hB
  let hG : RationalCusp G := ((RationalCusp.coordinate_zpow (-e)).mul hF).congr
    (by filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0); exact (hGe z hz).symm)
  have hAna := hGA 0 (Metric.mem_ball_self hρ)
  have hGlo : 0 ≤ hG.series.orderTop := by
    have hG' := hG.series_spec hAna.meromorphicAt
    rw [laurentSeries_mk_of_analyticAt hAna] at hG'
    apply HahnSeries.le_orderTop_iff_forall.mpr
    intro n hn
    have hL := congrArg (fun x : LaurentSeries ℂ ↦ x.coeff n) hG'
    change ((TauCeti.taylorSeries G 0 : LaurentSeries ℂ)).coeff n = _ at hL
    rw [PowerSeries.coeff_coe, ite_eq_left (by exact_mod_cast hn), rationalLaurent_coeff] at hL
    exact_mod_cast hL.symm
  have hEq : (fun z : ℂ ↦ z^e)*G =ᶠ[𝓝[≠] (0 : ℂ)] F := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    rw [Pi.mul_apply, hGe z hz]
    change z^e*(z^(-e)*F z) = _
    rw [← mul_assoc,← zpow_add₀ hz,add_neg_cancel,zpow_zero,one_mul]
  rw [← ((RationalCusp.coordinate_zpow e).mul hG).series_congr hF hEq,
    RationalCusp.series_mul (RationalCusp.coordinate_zpow e) hG, RationalCusp.series_coordinate_zpow]
  exact (by simpa only [HahnSeries.orderTop_single one_ne_zero,add_zero] using
    (add_le_add (show (e : WithTop ℤ) ≤ (HahnSeries.single e (1 : ℚ)).orderTop by
      rw [HahnSeries.orderTop_single one_ne_zero]) hGlo).trans HahnSeries.orderTop_add_le_mul)

end DegreeNine
