module

public import EllipticNeighborhoods.Projection.Standard
public import EllipticNeighborhoods.Formal.LocalInverse
public import EllipticNeighborhoods.Formal.JetCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Set Series
open scoped Topology Manifold

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {h : Walls d}
  {μ : ℝ} {B : g.Chart → ChartMap}

private theorem Adapted.normal_linear_ne_zero (hB : Adapted g Ω B) (i : g.Chart)
    {z : ℂ} (hz : z ∈ i.U) : coeff 1 ((X : Series) * (B i).R) z ≠ 0 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
  intro hz₀
  have he := ((hB i).2.2.1 z hz).2
  rw [hz₀, zero_mul] at he
  exact zero_ne_one he

private theorem hol_of_coeffsAnalytic {U : Set ℂ} {F : Series}
    (hF : ∀ z ∈ U, F ∈ coeffsAnalytic z) : hol U F :=
  fun k z hz ↦ (hF z hz k).differentiableAt.differentiableWithinAt

private theorem hol_mem_coeffsAnalytic {U : Set ℂ} {F : Series} (hU : IsOpen U)
    (hF : hol U F) {z : ℂ} (hz : z ∈ U) : F ∈ coeffsAnalytic z :=
  fun k ↦ (hF k).analyticAt (hU.mem_nhds hz)

private theorem transition_coeff_zero {H : Plane → Plane} {z w : ℂ}
    (hH : H (z, 0) = (w, 0)) :
    coeff 0 (jet (fun p ↦ (H p).1)) z = w ∧ coeff 0 (jet (fun p ↦ (H p).2)) z = 0 := by
  simp [coeff_jet_zero, hH]

theorem clears_transition_mul {m : ℕ} {f : g.S.M → ℂ}
    {i j : g.Chart} {z : ℂ} {l : ℤ × ℤ} (hz : z ∈ i.U) (hw : d.shift l z ∈ j.U)
    {u v : Plane → ℂ} (hu : Clears i m f u) (hv : Clears j m f v) :
    Prod.snd ^ m * (v ∘ change i j) =ᶠ[𝓝 (z, 0)]
      (Prod.snd ∘ change i j) ^ m * u := by
  let w := d.shift l z
  have haxis : change i j (z, 0) = (w, 0) := change_axis i j l z hz hw
  have ha := change_analytic i j l z hz hw
  have hvc := (hv.1 (w, 0) ⟨hw, rfl⟩).comp_of_eq ha haxis
  have huc := hu.1 (z, 0) ⟨hz, rfl⟩
  refine analytic_eventuallyEq_of_off_axis ((analyticAt_snd.pow m).mul hvc)
    (((analyticAt_snd.comp ha).pow m).mul huc) ?_
  have hcont : Tendsto (change i j) (𝓝 (z, 0)) (𝓝 (w, 0)) := by
    simpa only [haxis] using ha.continuousAt.tendsto
  filter_upwards [hcont.eventually (hv.2 w hw), hu.2 z hz,
    change_inverse_near i j l hz hw, eventually_chart_range_iff i hz,
    hcont.eventually (eventually_chart_range_iff j hw)] with q hq hq' hinv h₁ h₂ h0
  have ht : (change i j q).2 ≠ 0 := by
    intro hzero
    exact h0 (h₁.mp (hinv ▸ h₂.mpr hzero))
  simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
  rw [← hq ht, ← hq' h0, hinv]
  ring

theorem evaluate_jet_pow {f : Plane → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (z, 0)) (m : ℕ) :
    evaluate z (jet (f ^ m)) = evaluate z (jet f) ^ m := by
  induction m with
  | zero =>
      ext k
      simp only [pow_zero, coeff_evaluate, jet, coeff_mk, coeff_one]
      by_cases hk : k = 0
      · subst k
        simp
      · simp [iteratedDeriv_const, hk]
  | succ m ih =>
      rw [pow_succ f, jet_mul (hf.pow m) hf, ih, pow_succ]

theorem evaluate_clears_transition_mul {m : ℕ} {f : g.S.M → ℂ}
    {i j : g.Chart} {z : ℂ} {l : ℤ × ℤ} (hz : z ∈ i.U) (hw : d.shift l z ∈ j.U)
    {u v : Plane → ℂ} (hu : Clears i m f u) (hv : Clears j m f v) :
    (X : ℂ⟦X⟧) ^ m * evaluate z (alongTransition (change i j) (jet v)) =
      (evaluate z (alongTransition (change i j) X)) ^ m * evaluate z (jet u) := by
  have hc := change_analytic i j l z hz hw
  have haxis := change_axis i j l z hz hw
  have huc := hu.1 (z, 0) ⟨hz, rfl⟩
  have hvc := hv.1 (d.shift l z, 0) ⟨hw, rfl⟩
  have h := evaluate_eq_iff.mpr (jet_congr (clears_transition_mul hz hw hu hv))
  rw [jet_mul (analyticAt_snd.pow m) (hvc.comp_of_eq hc haxis),
    jet_mul ((analyticAt_snd.comp hc).pow m) huc, evaluate_jet_pow analyticAt_snd,
    evaluate_jet_pow (analyticAt_snd.comp hc), jet_snd,
    show evaluate z (X : Series) = X from map_X _,
    evaluate_eq_iff.mpr (jet_comp_alongTransition hvc hc haxis),
    evaluate_eq_iff.mpr (jet_comp_alongTransition analyticAt_snd hc haxis), jet_snd] at h
  exact h

private theorem standard_target_transition (hB : LocalStandard g Ω h μ B)
    {m : ℕ} {f : g.S.M → ℂ} {i j : g.Chart} {z : ℂ} (a : ℤ)
    (hz : z ∈ i.U) (hw : d.shift (a, 0) z ∈ j.U)
    {u v : Plane → ℂ} (hu : Clears i m f u) (hv : Clears j m f v) :
    sameAt z (alongTransition (change i j) ((B j).R ^ m * jet v)) ((B i).R ^ m * jet u) := by
  let H := change i j
  let Z := jet (Prod.fst ∘ H)
  let V := jet (Prod.snd ∘ H)
  have hc := transition_coeff_zero (change_axis i j (a, 0) z hz hw)
  let T := pullHom Z V z hc.2
  have hR : (B j).R ∈ coeffsAnalytic (coeff 0 Z z) :=
    hc.1.symm ▸ hol_mem_coeffsAnalytic j.U.isOpen (hB.1 j).2.1 hw
  have hV : jet v ∈ coeffsAnalytic (coeff 0 Z z) :=
    hc.1.symm ▸ jet_analytic (hv.1 _ ⟨hw, rfl⟩)
  let R' : coeffsAnalytic (coeff 0 Z z) := ⟨(B j).R, hR⟩
  let U' : coeffsAnalytic (coeff 0 Z z) := ⟨jet v, hV⟩
  let X' : coeffsAnalytic (coeff 0 Z z) := transverse
  have hVal : T (X' * R') = evaluate z ((X : Series) * (B i).R) :=
    evaluate_eq_iff.mpr ((hB.periodic_coords i j a hz hw).2)
  have hNum : (X : ℂ⟦X⟧) ^ m * T U' = (T X') ^ m * evaluate z (jet u) :=
    evaluate_clears_transition_mul hz hw hu hv
  apply evaluate_eq_iff.mp
  change T (R' ^ m * U') = evaluate z ((B i).R ^ m * jet u)
  apply mul_left_cancel₀ (pow_ne_zero m (X_ne_zero (R := ℂ)))
  calc
    (X : ℂ⟦X⟧) ^ m * T (R' ^ m * U') =
        (T R') ^ m * ((X : ℂ⟦X⟧) ^ m * T U') := by rw [map_mul, map_pow]; ac_rfl
    _ = (T (X' * R')) ^ m * evaluate z (jet u) := by
      rw [hNum, map_mul, mul_pow]
      ac_rfl
    _ = (X : ℂ⟦X⟧) ^ m * evaluate z ((B i).R ^ m * jet u) := by
      rw [hVal, map_mul, show evaluate z (X : Series) = X from map_X _, map_mul, map_pow, mul_pow]
      ac_rfl

private def translateSeries (a : ℂ) (F : Series) : Series :=
  PowerSeries.mk fun k z ↦ coeff k F (z + a)

private theorem coeff_translateSeries (a : ℂ) (F : Series) (k : ℕ) :
    coeff k (translateSeries a F) = fun z ↦ coeff k F (z + a) := coeff_mk _ _

private theorem pull_translateSeries (Z V F : Series) (a : ℂ) :
    pull Z V (translateSeries a F) = pull (Z + C (fun _ ↦ a)) V F := by
  ext m z
  have he : Z + C (fun _ ↦ a) - C (coeff 0 (Z + C (fun _ ↦ a))) = Z - C (coeff 0 Z) := by
    simp only [map_add, coeff_zero_C]
    ring
  simp only [pull, coeff_mk, he, coeff_translateSeries]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_comp_add_const, map_add, coeff_zero_C, Pi.add_apply]

private theorem alongTransition_congr {F G : Series} {H : Plane → Plane} {z w : ℂ}
    (hH : H (z, 0) = (w, 0)) (h : ∀ᶠ u in 𝓝 w, sameAt u F G) :
    sameAt z (alongTransition H F) (alongTransition H G) := by
  intro k
  apply coeff_pull_congr
  intro j _
  change coeff j F =ᶠ[𝓝 (coeff 0 (jet (fun p ↦ (H p).1)) z)] coeff j G
  rw [(transition_coeff_zero hH).1]
  exact h.mono fun _ hu ↦ hu j

private theorem local_standard_inverse_overlap (hB : LocalStandard g Ω h μ B)
    {m : ℕ} {f : g.S.M → ℂ} {i j : g.Chart} {z : ℂ} (a : ℤ)
    (hz : z ∈ i.U) (hw : d.shift (a, 0) z ∈ j.U)
    {u v : Plane → ℂ} (hu : Clears i m f u) (hv : Clears j m f v)
    {F G : Series} (hF : hol i.U F) (hG : hol j.U G)
    (hFu : sameOn i.U ((B i).act F) ((B i).R ^ m * jet u))
    (hGv : sameOn j.U ((B j).act G) ((B j).R ^ m * jet v)) :
    ∀ k, coeff k F z = coeff k G (d.shift (a, 0) z) := by
  let U := (i.U : Set ℂ) ∩ (fun w : ℂ ↦ w + (a : ℂ)) ⁻¹' j.U
  have hU : IsOpen U := i.U.isOpen.inter (j.U.isOpen.preimage (by fun_prop))
  have hzU : z ∈ U := ⟨hz, by simpa [Data.shift] using hw⟩
  have hG' : hol U (translateSeries a G) := by
    intro k t ht
    rw [coeff_translateSeries]
    exact (((hG k).analyticAt (j.U.isOpen.mem_nhds ht.2)).comp_of_eq
      (analyticAt_id.add analyticAt_const) rfl).differentiableAt.differentiableWithinAt
  have hmap : sameOn U ((B i).act F) ((B i).act (translateSeries a G)) := by
    intro t ht k
    have ht' : d.shift (a, 0) t ∈ j.U := by simpa [Data.shift] using ht.2
    have haxis := change_axis i j (a, 0) t ht.1 ht'
    have hzero := transition_coeff_zero haxis
    have htG : sameAt t (alongTransition (change i j) ((B j).act G))
        (pull (alongTransition (change i j) (B j).Z)
          (alongTransition (change i j) (X * (B j).R)) G) := by
      apply pull_comp_at
      · intro l
        rw [hzero.1]
        exact hol_mem_coeffsAnalytic j.U.isOpen (hB.1 j).1 ht' l
      · intro l
        rw [hzero.1]
        exact hol_mem_coeffsAnalytic j.U.isOpen (hB.1.hol_normal j) ht' l
      · rw [(B j).coeff_zero_normal]
      · exact hzero.2
      · intro l
        rw [hzero.1, hB.1.Z0 j ht']
        exact hol_mem_coeffsAnalytic j.U.isOpen hG ht' l
    have htr := hB.periodic_coords i j a ht.1 ht'
    have hpull : coeff k (pull (alongTransition (change i j) (B j).Z)
          (alongTransition (change i j) (X * (B j).R)) G) t =
        coeff k ((B i).act (translateSeries a G)) t := by
      rw [ChartMap.act, pull_translateSeries]
      exact (AgreeBelow.pull (m := k + 1) (by omega)
        (fun l _ ↦ htr.1 l) (fun l _ ↦ htr.2 l) G) k (Nat.lt_succ_self _)
    have he := alongTransition_congr haxis
      ((j.U.isOpen.eventually_mem ht').mono fun s hs ↦ hGv s hs)
    rw [hFu t ht.1 k, ← standard_target_transition hB a ht.1 ht' hu hv k, ← he k,
      htG k, hpull]
  have hsame := sameOn_of_pull_sameOn hU (fun k ↦ (hF k).mono inter_subset_left) hG'
    (fun t ht ↦ hB.1.Z0 i ht.1) (fun t _ ↦ by simp)
    (fun t ht ↦ hB.1.normal_linear_ne_zero i ht.1) hmap
  intro k
  simpa only [coeff_translateSeries, Data.shift, Int.cast_zero, zero_mul, add_zero] using hsame z hzU k

private theorem exp_logLift {x : ℂ} (hx : x ≠ 0) :
    Complex.exp (kappa * (Complex.log x / kappa)) = x := by
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ kappa_ne_zero, Complex.exp_log hx]

/-- An entire coefficientwise integer-periodic series descends to the punctured plane. -/
theorem exists_hol_onLog_of_int_periodic {G : Series} (hG : Entire G)
    (hper : ∀ (a : ℤ) (z : ℂ) k, coeff k G (z + a) = coeff k G z) :
    ∃ F : Series, hol {0}ᶜ F ∧ (∀ k, coeff k F 0 = 0) ∧ onLog F = G := by
  classical
  let F : Series := PowerSeries.mk fun k x ↦ if x = 0 then 0 else
    coeff k G (Complex.log x / kappa)
  have hF0 (k : ℕ) : coeff k F 0 = 0 := by simp [F]
  have he (k : ℕ) {z w : ℂ} (hzw : Complex.exp (kappa * z) = Complex.exp (kappa * w)) :
      coeff k G z = coeff k G w := by
    obtain ⟨a, ha⟩ := Complex.exp_eq_exp_iff_exists_int.mp hzw
    have hza : z = w + (a : ℂ) := by
      apply mul_left_cancel₀ kappa_ne_zero
      rw [mul_add, ha, mul_comm (a : ℂ)]
      rfl
    rw [hza, hper]
  have hFe (k : ℕ) (z : ℂ) : coeff k F (Complex.exp (kappa * z)) = coeff k G z := by
    have hz : Complex.exp (kappa * z) ≠ 0 := Complex.exp_ne_zero _
    simp only [F, coeff_mk, ite_eq_right hz]
    exact he k (exp_logLift hz)
  refine ⟨F, ?_, hF0, ?_⟩
  · intro k x hx
    have hx₀ : x ≠ 0 := hx
    let L : ℂ → ℂ := fun y ↦ Complex.log x / kappa + Complex.log (y / x) / kappa
    have hL : AnalyticAt ℂ L x :=
      analyticAt_const.add ((analyticAt_id.div_const.clog
        (by simpa only [id_eq, div_self hx₀] using Complex.one_mem_slitPlane)).div_const (c := kappa))
    have hEL {y : ℂ} (hy : y ≠ 0) : Complex.exp (kappa * L y) = y := by
      change Complex.exp (kappa * (Complex.log x / kappa + Complex.log (y / x) / kappa)) = y
      rw [mul_add, Complex.exp_add, exp_logLift hx₀, exp_logLift (div_ne_zero hy hx₀),
        ← mul_div_assoc, mul_div_cancel_left₀ _ hx₀]
    have hloc : (fun y ↦ coeff k G (L y)) =ᶠ[𝓝 x] coeff k F := by
      filter_upwards [isOpen_compl_singleton.eventually_mem hx] with y hy
      rw [← hEL hy, hFe]
      rw [hEL hy]
    exact (((hG k (L x)).comp_of_eq hL rfl).congr hloc).differentiableAt.differentiableWithinAt
  · ext k z
    rw [onLog, coeff_mk, hFe]

/-- The unique expansion in each choice of standard coordinates descends from the additive
cover, using the integer part of the standard transition law. -/
theorem existsUnique_standardExpansion (hΩ : Normalized g Ω) (hB : Presents g Ω h μ)
    {m : ℕ} (a : Am g.S m) : ∃! F : Series, StandardExpansion g Ω h μ a F := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨f, hf, he⟩ := a.property
  choose u hu using he
  have hlocal (i : g.Chart) : ∃ F : Series, hol i.U F ∧
      sameOn i.U ((B i).act F) ((B i).R ^ m * jet (u i)) := by
    have htarget : hol i.U ((B i).R ^ m * jet (u i)) := by
      refine hol_of_coeffsAnalytic fun z hz ↦ (coeffsAnalytic z).mul_mem
        ((coeffsAnalytic z).pow_mem (hol_mem_coeffsAnalytic i.U.isOpen (hB.1 i).2.1 hz) m)
        (jet_analytic ((hu i).1 (z, 0) ⟨hz, rfl⟩))
    exact exists_hol_pull_eq i.U.isOpen (hB.1 i).1 (hB.1.hol_normal i) htarget
      (fun z hz ↦ hB.1.Z0 i hz) (fun _ _ ↦ by simp)
      (fun z hz ↦ hB.1.normal_linear_ne_zero i hz)
  choose F hF heF using hlocal
  let i₀ : ℂ → g.Chart := fun z ↦ (patch_cover g.S z).choose
  have hi₀ (z : ℂ) : z ∈ (i₀ z).U := (patch_cover g.S z).choose_spec
  let L : Series := PowerSeries.mk fun k z ↦ coeff k (F (i₀ z)) z
  have hL (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) : sameAt z L (F i) := by
    intro k
    simp only [L, coeff_mk]
    have e := local_standard_inverse_overlap hB 0 (hi₀ z)
      (by simpa [Data.shift] using hz) (hu (i₀ z)) (hu i) (hF (i₀ z)) (hF i)
      (heF (i₀ z)) (heF i) k
    simpa [Data.shift] using e
  have hLa : Entire L := by
    intro k z
    refine ((hF (i₀ z) k).analyticAt ((i₀ z).U.isOpen.mem_nhds (hi₀ z))).congr ?_
    exact ((i₀ z).U.isOpen.eventually_mem (hi₀ z)).mono fun w hw ↦ (hL (i₀ z) hw k).symm
  have hLper (b : ℤ) (z : ℂ) (k : ℕ) : coeff k L (z + b) = coeff k L z := by
    have hw : d.shift (b, 0) z = z + b := by simp [Data.shift]
    have hgz : d.shift (b, 0) z ∈ (i₀ (z + b)).U := hw ▸ hi₀ (z + b)
    have e := local_standard_inverse_overlap hB b (hi₀ z) hgz
      (hu (i₀ z)) (hu (i₀ (z + b))) (hF (i₀ z)) (hF (i₀ (z + b)))
      (heF (i₀ z)) (heF (i₀ (z + b))) k
    rw [hw] at e
    simp only [L, coeff_mk]
    exact e.symm
  obtain ⟨G, hG, h0, hGL⟩ := exists_hol_onLog_of_int_periodic hLa hLper
  have hstd : StandardExpansion g Ω h μ a G := by
    refine ⟨hG, h0, B, hB, fun i ↦ ⟨u i, ⟨f, hf, hu i⟩, ?_⟩⟩
    intro z hz k
    rw [hGL, ChartMap.act, coeff_pull_congr (G := F i) (fun j _ ↦ ?_)]
    · exact heF i z hz k
    · rw [hB.1.Z0 i hz]
      exact (i.U.isOpen.eventually_mem hz).mono fun w hw ↦ hL i hw j
  exact ⟨G, hstd, fun _ hG' ↦ hG'.unique hΩ hstd⟩

end EllipticNeighborhoods
