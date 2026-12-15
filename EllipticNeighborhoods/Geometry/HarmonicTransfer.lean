module

public import EllipticNeighborhoods.Geometry.KernelDescent
public import EllipticNeighborhoods.Geometry.SmoothForm
public import EllipticNeighborhoods.Geometry.CoverComparison
public import EllipticNeighborhoods.Formal.LocalInverse

/-! Transfer from standard coordinates to the local charts of the completed surface. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology ContDiff

/-- Smooth kernel coordinates in the holomorphic frame, with the wall transition
laws on every finite transverse quotient. -/
structure HarmonicStandardData {d : Data} (A : Global d) (h : Walls d) (μ : ℝ) where
  Z : Series
  T : Series
  smoothZ : ∀ j, ContDiff ℝ ∞ (coeff j Z)
  smoothT : ∀ j, ContDiff ℝ ∞ (coeff j T)
  base : ∀ z : ℂ, coeff 0 Z z = z
  normal_zero : coeff 0 T = 0
  normal_one : coeff 1 T = 1
  kernelZ : kernelOp d (readGlobal A) Z = 0
  kernelT : kernelOp d (readGlobal A) T = 0
  form : PreservesForm d (readGlobal A) Z (tail T) 1 Set.univ
  deckZ : ∀ M ss, IsSlopeList d μ M ss → ∀ (a : ℤ) (b : ℕ),
    EqBelow (M+1) (deckPull d (a, b) Z)
      (pull Z T ((standardStep h ss)^[b] (Series.base + C (fun _ ↦ (a : ℂ)))))
  deckT : ∀ M ss, IsSlopeList d μ M ss → ∀ (a : ℤ) (b : ℕ),
    EqBelow (M+1) (deckPull d (a, b) T) (pull Z T ((standardStep h ss)^[b] X))

namespace HarmonicStandardData

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {A : Global d}
  {h : Walls d} {μ : ℝ} {B : g.Chart → ChartMap}
  (s : HarmonicStandardData A h μ) (b : Adapted g Ω B)

include b in
theorem exists_preimages (i : g.Chart) : ∃ Z T : Series,
    hol i.U Z ∧ hol i.U T ∧ sameOn i.U ((B i).act Z) Series.base ∧
      sameOn i.U ((B i).act T) X := by
  have hn (z : ℂ) (hz : z ∈ i.U) : coeff 1 ((X : Series) * (B i).R) z ≠ 0 := by
    rw [b.T1 i hz]
    exact inv_ne_zero (conormal_ne g i hz)
  obtain ⟨Z, hZ, heZ⟩ := exists_hol_pull_eq i.U.isOpen (b i).1 (b.hol_normal i)
    (fun j z _ ↦ (entire_base j z).differentiableAt.differentiableWithinAt) (fun _ hz ↦ b.Z0 i hz)
    (fun _ _ ↦ by simp) hn
  obtain ⟨T, hT, heT⟩ := exists_hol_pull_eq i.U.isOpen (b i).1 (b.hol_normal i)
    (fun j z _ ↦ (entire_X j z).differentiableAt.differentiableWithinAt) (fun _ hz ↦ b.Z0 i hz)
    (fun _ _ ↦ by simp) hn
  exact ⟨Z, T, hZ, hT, heZ, heT⟩

def srcZ (i : g.Chart) : Series := (exists_preimages b i).choose
def srcT (i : g.Chart) : Series := (exists_preimages b i).choose_spec.choose

private theorem src_data (i : g.Chart) :
    hol i.U (srcZ b i) ∧ hol i.U (srcT b i) ∧
      sameOn i.U ((B i).act (srcZ b i)) Series.base ∧ sameOn i.U ((B i).act (srcT b i)) X :=
  (exists_preimages b i).choose_spec.choose_spec

private theorem srcZ0 (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) : coeff 0 (srcZ b i) z = z := by
  have h := (src_data b i).2.2.1 z hz 0
  rw [ChartMap.act, coeff_zero_pull, b.Z0 i hz] at h
  simpa only [Series.base, coeff_zero_C, id_eq] using h

private theorem srcT0 (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) : coeff 0 (srcT b i) z = 0 := by
  have h := (src_data b i).2.2.2 z hz 0
  rw [ChartMap.act, coeff_zero_pull, b.Z0 i hz] at h
  simpa only [coeff_X, ite_eq_right (by decide : (0 : ℕ) ≠ 1), Pi.zero_apply] using h

private theorem srcT1 (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) :
    coeff 1 (srcT b i) z = conormal g i z := by
  have h := (src_data b i).2.2.2 z hz 1
  have hv : ∀ j < 1, coeff j (srcT b i) =ᶠ[𝓝 (coeff 0 (B i).Z z)] 0 := by
    intro j hj
    have e : j = 0 := by omega
    subst j
    rw [b.Z0 i hz]
    exact (i.U.isOpen.eventually_mem hz).mono fun _ hw ↦ srcT0 b i hw
  rw [ChartMap.act, coeff_pull_of_vanish (by simp) _ hv, b.Z0 i hz, b.T1 i hz, pow_one] at h
  have he : coeff 1 (srcT b i) z * (conormal g i z)⁻¹ = 1 := by simpa using h
  exact (mul_inv_eq_iff_eq_mul₀ (conormal_ne g i hz)).mp he |>.trans (one_mul _)

/-- The original base coordinate expressed in the global smooth coordinates. -/
def chartZ (i : g.Chart) : Series := pull s.Z s.T (srcZ b i)

/-- The original transverse coordinate expressed in the global smooth coordinates. -/
def chartT (i : g.Chart) : Series := pull s.Z s.T (srcT b i)

include b in
private theorem analytic_act (i : g.Chart) {F : Series} {z : ℂ} (hz : z ∈ i.U)
    (hF : F ∈ coeffsAnalytic z) : (B i).act F ∈ coeffsAnalytic z := by
  apply analytic_coeff_pull (b.analytic_Z i hz) (b.analytic_T i hz)
  rw [b.Z0 i hz]
  exact hF

private theorem pull_identity (F : Series) : pull Series.base X F = F := by
  ext m w
  rw [Series.base, coeff_pull_C, Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self m))]
  · simp [coeff_X_pow]
  · intro j _ hj
    simp [coeff_X_pow, Ne.symm hj]
include b in
private theorem reverse_coord (i : g.Chart) {F : Series} (hF : Entire F) :
    sameOn i.U (pull (srcZ b i) (srcT b i) ((B i).act F)) F := by
  let G := pull (srcZ b i) (srcT b i) ((B i).act F)
  have han (w : ℂ) (hw : w ∈ i.U) : (B i).act F ∈ coeffsAnalytic w :=
    analytic_act b i hw (fun j ↦ hF j w)
  have hG : hol i.U G := by
    intro j w hw
    have hZ := fun k ↦ ((src_data b i).1 k).analyticAt (i.U.isOpen.mem_nhds hw)
    have hT := fun k ↦ ((src_data b i).2.1 k).analyticAt (i.U.isOpen.mem_nhds hw)
    have hh := analytic_coeff_pull (F := (B i).act F) hZ hT (by rw [srcZ0 b i hw]; exact han w hw) j
    exact hh.differentiableAt.differentiableWithinAt
  have he : sameOn i.U ((B i).act G) ((B i).act F) := by
    intro w hw m
    have hh := pull_comp_at (Z := srcZ b i) (V := srcT b i) (Z' := (B i).Z)
      (V' := X * (B i).R) (F := (B i).act F) (z := w)
      (by rw [b.Z0 i hw]; exact fun j ↦ ((src_data b i).1 j).analyticAt (i.U.isOpen.mem_nhds hw))
      (by rw [b.Z0 i hw]; exact fun j ↦ ((src_data b i).2.1 j).analyticAt (i.U.isOpen.mem_nhds hw))
      (by rw [b.Z0 i hw]; exact (i.U.isOpen.eventually_mem hw).mono fun _ ht ↦ srcT0 b i ht)
      (by simp) (by rw [b.Z0 i hw, srcZ0 b i hw]; exact han w hw)
    rw [ChartMap.act, hh m]
    have hB := AgreeBelow.pull (m := m+1) (by omega)
      (fun j _ ↦ (src_data b i).2.2.1 w hw j) (fun j _ ↦ (src_data b i).2.2.2 w hw j) ((B i).act F)
    exact (hB m (Nat.lt_succ_self m)).trans (by
      rw [pull_identity]
      rfl)
  exact sameOn_of_pull_sameOn i.U.isOpen hG
    (fun j w _ ↦ (hF j w).differentiableAt.differentiableWithinAt)
    (fun _ hw ↦ b.Z0 i hw) (fun _ _ ↦ by simp)
    (fun _ hw ↦ b.T1 i hw ▸ inv_ne_zero (conormal_ne g i hw)) he

/-- An adapted analytic series has the same pullback in the smooth chart coordinates
as its original expression in standard coordinates. -/
theorem chart_pull (i : g.Chart) {F : Series} {z : ℂ} (hz : z ∈ i.U)
    (hF : F ∈ coeffsAnalytic z) :
    sameAt z (pull (s.chartZ b i) (s.chartT b i) ((B i).act F)) (pull s.Z s.T F) := by
  have hnear (m : ℕ) :
      coeff m (pull (srcZ b i) (srcT b i) ((B i).act F)) =ᶠ[𝓝 z] coeff m F := by
    have hne (j : ℕ) (hj : j ≤ m) : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ (coeff j F) w :=
      (hF j).eventually_analyticAt
    have hfinite := (Finset.eventually_all (Finset.range (m+1))).2
      (fun j hj ↦ hne j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    filter_upwards [i.U.isOpen.eventually_mem hz, hfinite] with w hw hwa
    -- The pointwise version only needs analytic coefficients up to the degree in use.
    let F' : Series := PowerSeries.mk fun j ↦ if j ≤ m then coeff j F else 0
    have hF' : F' ∈ coeffsAnalytic w := by
      intro j
      rw [coeff_mk]
      split_ifs with hj
      · exact hwa j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      · exact analyticAt_const
    have he := pull_comp_at (Z := (B i).Z) (V := X * (B i).R) (F := F')
      (Z' := srcZ b i) (V' := srcT b i) (z := w)
      (by rw [srcZ0 b i hw]; exact b.analytic_Z i hw)
      (by rw [srcZ0 b i hw]; exact b.analytic_T i hw)
      (by rw [ChartMap.coeff_zero_normal]) (srcT0 b i hw)
      (by rw [srcZ0 b i hw, b.Z0 i hw]; exact hF')
    have hB := AgreeBelow.pull (m := m+1) (by omega)
      (fun j _ ↦ reverse_coord b i entire_base w hw j)
      (fun j _ ↦ reverse_coord b i entire_X w hw j) F'
    have hc : coeff m (pull (srcZ b i) (srcT b i) ((B i).act F)) w =
        coeff m (pull (srcZ b i) (srcT b i) ((B i).act F')) w := by
      apply coeff_pull_congr
      intro k hk
      apply Eventually.of_forall
      intro u
      apply coeff_pull_congr
      intro j hj
      apply Eventually.of_forall
      simp only [F', coeff_mk, ite_eq_left (hj.trans hk), implies_true]
    rw [hc, ChartMap.act, he m, ← ChartMap.act_base, ← ChartMap.act_X, hB m (Nat.lt_succ_self m)]
    rw [pull_identity]
    simp [F']
  have he := pull_comp_at (Z := srcZ b i) (V := srcT b i) (Z' := s.Z) (V' := s.T)
    (F := (B i).act F) (z := z)
    (by rw [s.base]; exact fun j ↦ ((src_data b i).1 j).analyticAt (i.U.isOpen.mem_nhds hz))
    (by rw [s.base]; exact fun j ↦ ((src_data b i).2.1 j).analyticAt (i.U.isOpen.mem_nhds hz))
    (by rw [s.base]; exact (i.U.isOpen.eventually_mem hz).mono fun _ hw ↦ srcT0 b i hw)
    (by rw [s.normal_zero]; rfl) (by rw [s.base, srcZ0 b i hz]; exact analytic_act b i hz hF)
  intro m
  rw [chartZ, chartT, ← he m]
  apply coeff_pull_congr
  intro j _
  rw [s.base]
  exact hnear j

theorem chartZ0 (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) : coeff 0 (s.chartZ b i) z = z := by
  rw [chartZ, coeff_zero_pull, s.base, srcZ0 b i hz]

theorem chartT0 (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) : coeff 0 (s.chartT b i) z = 0 := by
  rw [chartT, coeff_zero_pull, s.base, srcT0 b i hz]

theorem chartT1 (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) :
    coeff 1 (s.chartT b i) z = conormal g i z := by
  rw [chartT, coeff_pull_of_vanish (z := z) (m := 1) (by rw [s.normal_zero]; rfl),
    s.base, srcT1 b i hz, s.normal_one, Pi.one_apply, one_pow, mul_one]
  intro j hj
  have e : j = 0 := by omega
  subst j
  rw [s.base]
  exact (i.U.isOpen.eventually_mem hz).mono fun _ hw ↦ srcT0 b i hw

private theorem analytic_srcZ (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) : srcZ b i ∈ coeffsAnalytic z :=
  fun j ↦ ((src_data b i).1 j).analyticAt (i.U.isOpen.mem_nhds hz)

private theorem analytic_srcT (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) : srcT b i ∈ coeffsAnalytic z :=
  fun j ↦ ((src_data b i).2.1 j).analyticAt (i.U.isOpen.mem_nhds hz)

private theorem transition_pos_aux (L Q : Series) (i j : g.Chart) (a : ℤ) (n : ℕ)
    (localStd : LocalStandard g Ω h μ B)
    (z : ℂ) (hi : z ∈ i.U) (hj : d.shift (a, n) z ∈ j.U)
    (hL : hol j.U L) (hQ : sameOn j.U ((B j).act L) Q) :
    sameAt z (pull (s.chartZ b i) (s.chartT b i) (i.transfer j Q))
      (deckPull d (a, n) (pull s.Z s.T L)) := by
  intro m
  obtain ⟨ss, hs, hglue⟩ := localStd.2 m
  let sz := (standardStep h ss)^[n] (Series.base + C (fun _ ↦ (a : ℂ)))
  let st := (standardStep h ss)^[n] X
  have ha : Entire (C (fun _ : ℂ ↦ (a : ℂ)) : Series) := by
    intro k w; rw [coeff_C]; split <;> exact analyticAt_const
  have hsz := entire_standardIterate h ss n (entire_base.add ha)
  have hst := entire_standardIterate h ss n entire_X
  have hst0 : coeff 0 st = 0 := by
    funext w
    simp [st, coeff_zero_standardIterate]
  have hsz0 (w : ℂ) : coeff 0 sz w = d.shift (a, n) w := by
    simp only [sz, coeff_zero_standardIterate, map_add, Pi.add_apply, Series.base,
      coeff_zero_C, id_eq, Data.shift, Int.cast_natCast]
    ring
  let H := pull sz st L
  have hH (w : ℂ) (hw : d.shift (a, n) w ∈ j.U) : H ∈ coeffsAnalytic w :=
    analytic_coeff_pull (fun k ↦ hsz k w) (fun k ↦ hst k w)
      (by rw [hsz0]; exact fun k ↦ (hL k).analyticAt (j.U.isOpen.mem_nhds hw))
  have nhs : ∀ᶠ w in 𝓝 z, w ∈ i.U ∧ d.shift (a, n) w ∈ j.U := by
    have hc : Continuous (d.shift (a,n)) := by unfold Data.shift; fun_prop
    exact (i.U.isOpen.eventually_mem hi).and (hc.continuousAt.eventually (j.U.isOpen.eventually_mem hj))
  have he (w : ℂ) (hw : w ∈ i.U) (ht : d.shift (a,n) w ∈ j.U) (k : ℕ) (hk : k ≤ m) :
      coeff k (i.transfer j Q) w = coeff k ((B i).act H) w := by
    have oh : Overlap i j w (d.shift (a,n) w) := ⟨hw, ht, d.proj_shift _ _⟩
    have hq : coeff k (i.transfer j Q) w = coeff k (i.transfer j ((B j).act L)) w := by
      apply coeff_pull_congr
      intro p _
      change coeff p Q =ᶠ[𝓝 (coeff 0 (i.transZ j) w)] coeff p ((B j).act L)
      rw [oh.Z0]
      exact (j.U.isOpen.eventually_mem ht).mono fun u hu ↦ (hQ u hu p).symm
    rw [hq]
    have hjc := pull_comp_at (Z := (B j).Z) (V := X * (B j).R)
      (Z' := i.transZ j) (V' := i.transT j) (F := L) (z := w)
      (by rw [oh.Z0]; exact b.analytic_Z j ht) (by rw [oh.Z0]; exact b.analytic_T j ht)
      (by rw [ChartMap.coeff_zero_normal]) oh.T0.eq_of_nhds
      (by rw [oh.Z0, b.Z0 j ht]; exact fun k ↦ (hL k).analyticAt (j.U.isOpen.mem_nhds ht))
    have hic := pull_comp_at (Z := sz) (V := st)
      (Z' := (B i).Z) (V' := X * (B i).R) (F := L) (z := w)
      (fun p ↦ hsz p _) (fun p ↦ hst p _) (by rw [hst0])
      (by simp) (by rw [b.Z0 i hw, hsz0]; exact fun p ↦ (hL p).analyticAt (j.U.isOpen.mem_nhds ht))
    have hh := hglue i j a n w hw ht
    change coeff k (pull (i.transZ j) (i.transT j) (pull (B j).Z (X * (B j).R) L)) w =
      coeff k (pull (B i).Z (X * (B i).R) (pull sz st L)) w
    rw [hjc k, hic k]
    exact (AgreeBelow.pull (m := m+1) (by omega)
      (fun p hp ↦ hh.1 p (Nat.lt_succ_iff.mp hp))
      (fun p hp ↦ hh.2 p (Nat.lt_succ_iff.mp hp)) L) k (Nat.lt_succ_iff.mpr hk)
  rw [coeff_pull_congr (G := (B i).act H) (fun k hk ↦ by
    rw [s.chartZ0 b i hi]
    exact nhs.mono fun w hw ↦ he w hw.1 hw.2 k hk), s.chart_pull b i hi (hH z hj) m,
    HarmonicChartData.deckPull_pull]
  have comp := pull_comp_at (Z := sz) (V := st) (Z' := s.Z) (V' := s.T) (F := L) (z := z)
    (fun p ↦ hsz p _) (fun p ↦ hst p _) (by rw [hst0]) (by rw [s.normal_zero]; rfl)
    (by rw [s.base, hsz0]; exact fun p ↦ (hL p).analyticAt (j.U.isOpen.mem_nhds hj))
  rw [comp m]
  exact (AgreeBelow.pull (m := m+1) (by omega)
    (fun p hp ↦ (congrFun (s.deckZ m ss hs a n p hp) z).symm)
    (fun p hp ↦ (congrFun (s.deckT m ss hs a n p hp) z).symm) L) m (Nat.lt_succ_self m)

theorem transition_pos (localStd : LocalStandard g Ω h μ B)
    (i j : g.Chart) (a : ℤ) (n : ℕ) (z : ℂ)
    (hi : z ∈ i.U) (hj : d.shift (a, n) z ∈ j.U) :
    sameAt z (pull (s.chartZ b i) (s.chartT b i) (i.transZ j)) (deckPull d (a,n) (s.chartZ b j)) ∧
      sameAt z (pull (s.chartZ b i) (s.chartT b i) (i.transT j)) (deckPull d (a,n) (s.chartT b j)) := by
  have eZ := s.transition_pos_aux b (srcZ b j) Series.base i j a n localStd z hi hj
    (src_data b j).1 (src_data b j).2.2.1
  have eT := s.transition_pos_aux b (srcT b j) X i j a n localStd z hi hj
    (src_data b j).2.1 (src_data b j).2.2.2
  change sameAt z (pull (s.chartZ b i) (s.chartT b i)
    (pull (i.transZ j) (i.transT j) Series.base)) _ at eZ
  change sameAt z (pull (s.chartZ b i) (s.chartT b i)
    (pull (i.transZ j) (i.transT j) X)) _ at eT
  rw [pull_base_eq] at eZ
  refine ⟨eZ, ?_⟩
  have he : Overlap i j z (d.shift (a,n) z) := ⟨hi, hj, d.proj_shift _ _⟩
  intro m
  rw [show s.chartT b j = pull s.Z s.T (srcT b j) from rfl, ← eT m]
  apply coeff_pull_congr
  intro k _
  rw [s.chartZ0 b i hi]
  exact he.T0.mono fun _ hw ↦ (pull_X_at hw k).symm

private theorem deck_sameAt (l : ℤ × ℤ) {w : ℂ} {F G : Series}
    (h : sameAt (d.shift l w) F G) :
    sameAt w (deckPull d l F) (deckPull d l G) := by
  intro k
  rw [deckPull, deckPull, coeff_mk, coeff_mk, h k]

private theorem trans_self (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) :
    sameAt z (i.transZ i) Series.base ∧ sameAt z (i.transT i) X := by
  have he : change i i =ᶠ[𝓝 (z,0)] id := by
    exact (i.e.open_target.eventually_mem (i.axis_mem_target hz)).mono fun u hu ↦ i.e.right_inv hu
  constructor
  · rw [Patch.transZ, ← jet_fst]
    exact jet_congr (he.mono fun _ e ↦ congrArg Prod.fst e)
  · rw [Patch.transT, ← jet_snd]
    exact jet_congr (he.mono fun _ e ↦ congrArg Prod.snd e)

theorem transition_all (localStd : LocalStandard g Ω h μ B)
    (i j : g.Chart) (l : ℤ × ℤ) (z : ℂ)
    (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) :
    sameAt z (pull (s.chartZ b i) (s.chartT b i) (i.transZ j)) (deckPull d l (s.chartZ b j)) ∧
      sameAt z (pull (s.chartZ b i) (s.chartT b i) (i.transT j)) (deckPull d l (s.chartT b j)) := by
  obtain ⟨a,n⟩ := l
  cases n with
  | ofNat n => exact s.transition_pos b localStd i j a n z hi hj
  | negSucc n =>
    let l : ℤ × ℤ := (a, Int.negSucc n)
    let w := d.shift l z
    let l' : ℤ × ℤ := (-a, ((n+1 : ℕ) : ℤ))
    have inv_shift : d.shift l' w = z := by
      simp only [w, l, l', Data.shift, Int.cast_neg, Int.cast_natCast, Int.cast_negSucc]
      push_cast
      ring
    have hrev := s.transition_pos b localStd j i (-a) (n+1) w hj (inv_shift ▸ hi)
    have hZ := deck_sameAt l hrev.1
    have hT := deck_sameAt l hrev.2
    have hadd : l + l' = (0,0) := by
      ext <;> simp [l,l']
      omega
    have hzero (F : Series) : deckPull d (0,0) F = F := by
      ext m x
      simp [deckPull, Data.factor, Data.shift]
    change sameAt z (deckPull d l (pull (s.chartZ b j) (s.chartT b j) (j.transZ i)))
      (deckPull d l (deckPull d l' (s.chartZ b i))) at hZ
    change sameAt z (deckPull d l (pull (s.chartZ b j) (s.chartT b j) (j.transT i)))
      (deckPull d l (deckPull d l' (s.chartT b i))) at hT
    rw [deckPull_comp, hadd, hzero] at hZ hT
    have o : Overlap i j z w := ⟨hi,hj,d.proj_shift l z⟩
    have hevent : ∀ᶠ u in 𝓝 w, ∃ v, Overlap j i u v := by
      have hc : Continuous (d.shift l') := by unfold Data.shift; fun_prop
      have hnext : ∀ᶠ u in 𝓝 w, d.shift l' u ∈ i.U :=
        hc.continuousAt.eventually (i.U.isOpen.eventually_mem (inv_shift ▸ hi))
      filter_upwards [j.U.isOpen.eventually_mem hj, hnext] with u hu hv
      exact ⟨d.shift l' u, hu, hv, d.proj_shift _ _⟩
    have hnearZ (k : ℕ) : coeff k (j.transfer i (i.transZ j)) =ᶠ[𝓝 w] coeff k Series.base := by
      filter_upwards [hevent] with u hu
      obtain ⟨v, e⟩ := hu
      have hh := e.composition e.symm (F := Series.base) (entire_base · u)
      change sameAt u (j.transfer i (pull (i.transZ j) (i.transT j) Series.base))
        (pull (j.transZ j) (j.transT j) Series.base) at hh
      rw [pull_base_eq, pull_base_eq] at hh
      exact (hh k).trans ((trans_self j e.left).1 k)
    have hnearT (k : ℕ) : coeff k (j.transfer i (i.transT j)) =ᶠ[𝓝 w] coeff k X := by
      filter_upwards [hevent] with u hu
      obtain ⟨v, e⟩ := hu
      have hh := e.composition e.symm (F := X) (entire_X · u)
      have hd : coeff k (j.transfer i (i.transfer j X)) u = coeff k (j.transfer i (i.transT j)) u := by
        apply coeff_pull_congr
        intro p _
        rw [show coeff 0 (jet (fun x ↦ (change j i x).1)) u = v from e.Z0]
        exact e.symm.T0.mono fun _ hy ↦ pull_X_at hy p
      have hh' := hh k
      rw [hd] at hh'
      exact hh'.trans ((pull_X_at (e.trans e.symm).T0.eq_of_nhds k).trans ((trans_self j e.left).2 k))
    have hcomp (Q Q' : Series) (hQ : Q ∈ coeffsAnalytic z)
        (hn : ∀ k, coeff k (j.transfer i Q) =ᶠ[𝓝 w] coeff k Q') :
        sameAt z (pull (s.chartZ b i) (s.chartT b i) Q)
          (deckPull d l (pull (s.chartZ b j) (s.chartT b j) Q')) := by
      have ha := pull_comp_at (Z := j.transZ i) (V := j.transT i)
        (Z' := s.chartZ b j) (V' := s.chartT b j) (F := Q) (z := w)
        (by rw [s.chartZ0 b j hj]; exact o.symm.Z)
        (by rw [s.chartZ0 b j hj]; exact o.symm.T)
        (by rw [s.chartZ0 b j hj]; exact o.symm.T0)
        (s.chartT0 b j hj) (by rw [s.chartZ0 b j hj, o.symm.Z0]; exact hQ)
      intro m
      have hh := AgreeBelow.pull (m := m+1) (by omega)
        (fun k _ ↦ (hZ k).symm) (fun k _ ↦ (hT k).symm) Q m (Nat.lt_succ_self m)
      rw [hh, ← HarmonicChartData.deckPull_pull]
      apply deck_sameAt l
      intro k
      rw [← ha k]
      apply coeff_pull_congr
      intro p _
      rw [s.chartZ0 b j hj]
      exact hn p
    have heZ := hcomp _ _ o.Z hnearZ
    have heT := hcomp _ _ o.T hnearT
    rw [pull_base_eq] at heZ
    refine ⟨heZ, ?_⟩
    intro m
    refine (heT m).trans ?_
    apply deck_sameAt l
    exact pull_X_at (s.chartT0 b j hj)

theorem chartZ_smooth (i : g.Chart) (m : ℕ) :
    ContDiffOn ℝ ∞ (coeff m (s.chartZ b i)) i.U := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  apply HarmonicChartData.contDiffAt_coeff_pull
    (fun j ↦ (s.smoothZ j).contDiffAt) (fun j ↦ (s.smoothT j).contDiffAt)
  rw [s.base]
  exact analytic_srcZ b i hz

theorem chartT_smooth (i : g.Chart) (m : ℕ) :
    ContDiffOn ℝ ∞ (coeff m (s.chartT b i)) i.U := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  apply HarmonicChartData.contDiffAt_coeff_pull
    (fun j ↦ (s.smoothZ j).contDiffAt) (fun j ↦ (s.smoothT j).contDiffAt)
  rw [s.base]
  exact analytic_srcT b i hz

private theorem chartT_zero_near (i : g.Chart) (z : ℂ) (hz : z ∈ i.U) :
    coeff 0 (s.chartT b i) =ᶠ[𝓝 z] 0 :=
  (i.U.isOpen.eventually_mem hz).mono fun _ hw ↦ s.chartT0 b i hw

theorem chartZ_kernel (i : g.Chart) :
    sameOn i.U (kernelOp d (readGlobal A) (s.chartZ b i)) 0 := by
  intro z hz
  apply pull_kernel_at (fun j ↦ (s.smoothZ j).contDiffAt) (fun j ↦ (s.smoothT j).contDiffAt)
    (analyticAt_id.congr (Eventually.of_forall fun w ↦ (s.base w).symm)) (by rw [s.normal_zero])
    (by rw [s.kernelZ]; exact fun _ ↦ rfl) (by rw [s.kernelT]; exact fun _ ↦ rfl)
  rw [s.base]
  exact analytic_srcZ b i hz

theorem chartT_kernel (i : g.Chart) :
    sameOn i.U (kernelOp d (readGlobal A) (s.chartT b i)) 0 := by
  intro z hz
  apply pull_kernel_at (fun j ↦ (s.smoothZ j).contDiffAt) (fun j ↦ (s.smoothT j).contDiffAt)
    (analyticAt_id.congr (Eventually.of_forall fun w ↦ (s.base w).symm)) (by rw [s.normal_zero])
    (by rw [s.kernelZ]; exact fun _ ↦ rfl) (by rw [s.kernelT]; exact fun _ ↦ rfl)
  rw [s.base]
  exact analytic_srcT b i hz

private theorem standardJacobian : sameOn Set.univ (smoothJacobian s.Z s.T) (tail s.T) := by
  have hh := s.form.1
  change sameOn Set.univ (1 * ((tail s.T + euler (tail s.T)) * nabla d s.Z -
    (nabla d (tail s.T) - conn d * tail s.T) * euler s.Z)) (tail s.T) at hh
  rw [one_mul, form_first_jacobian] at hh
  have e : X * tail s.T = s.T := by
    ext j w
    cases j with
    | zero => simp [s.normal_zero]
    | succ k => simp [coeff_tail]
  simpa only [e] using hh

private theorem chart_jacobian (i : g.Chart) :
    sameOn i.U (pull (s.chartZ b i) (s.chartT b i) (density Ω i) *
      smoothJacobian (s.chartZ b i) (s.chartT b i)) (tail (s.chartT b i)) := by
  intro z hz
  let Z := s.chartZ b i
  let T := s.chartT b i
  let U := (B i).Z
  let V := X * (B i).R
  let p := Series.evaluate z
  have eqZ : Near z (pull Z T U) s.Z := by
    intro k
    filter_upwards [i.U.isOpen.eventually_mem hz] with w hw
    have hh := s.chart_pull b i hw (fun j ↦ entire_base j w) k
    rwa [ChartMap.act_base, pull_base_eq] at hh
  have eqT : Near z (pull Z T V) s.T := by
    intro k
    filter_upwards [i.U.isOpen.eventually_mem hz] with w hw
    have hh := s.chart_pull b i hw (fun j ↦ entire_X j w) k
    rwa [ChartMap.act_X, pull_X_at (by rw [s.normal_zero]; rfl)] at hh
  have hp0 : coeff 0 T =ᶠ[𝓝 z] 0 := s.chartT_zero_near b i z hz
  have hpZ (k : ℕ) : ContDiffAt ℝ ∞ (coeff k Z) z :=
    (s.chartZ_smooth b i k).contDiffAt (i.U.isOpen.mem_nhds hz)
  have hpT (k : ℕ) : ContDiffAt ℝ ∞ (coeff k T) z :=
    (s.chartT_smooth b i k).contDiffAt (i.U.isOpen.mem_nhds hz)
  have hZ0 : AnalyticAt ℂ (coeff 0 Z) z :=
    analyticAt_id.congr ((i.U.isOpen.eventually_mem hz).mono fun _ hw ↦ (s.chartZ0 b i hw).symm)
  have hU : U ∈ coeffsAnalytic (coeff 0 Z z) := by
    rw [s.chartZ0 b i hz]; exact b.analytic_Z i hz
  have hV : V ∈ coeffsAnalytic (coeff 0 Z z) := by
    rw [s.chartZ0 b i hz]; exact b.analytic_T i hz
  have hρ : density Ω i ∈ coeffsAnalytic (coeff 0 Z z) := by
    rw [s.chartZ0 b i hz]; exact density_analytic Ω i hz
  have hJ : jacobian U V ∈ coeffsAnalytic (coeff 0 Z z) := by
    let a := coeffsAnalytic (coeff 0 Z z)
    exact a.sub_mem (a.mul_mem (Axis.vertical.analytic hV) (Axis.horizontal.analytic hU))
      (a.mul_mem (Axis.horizontal.analytic hV) (Axis.vertical.analytic hU))
  have hj := smoothJacobian_pull hpZ hpT hZ0 hp0 hU hV
  rw [Near.smoothJacobian eqZ eqT, evaluate_eq_iff.mpr (s.standardJacobian z trivial)] at hj
  have hne : Near (coeff 0 Z z) (X * jacobian U V) (V * density Ω i) := by
    rw [s.chartZ0 b i hz]
    exact fun k ↦ (i.U.isOpen.eventually_mem hz).mono fun _ hw ↦ (b.logPair i hw).2 k
  have hX : (X : Series) ∈ coeffsAnalytic (coeff 0 Z z) := transverse.property
  have he := hne.pull T
  rw [evaluate_eq_iff.mpr (pull_mul_at hp0.eq_of_nhds hX hJ),
    evaluate_eq_iff.mpr (pull_mul_at hp0.eq_of_nhds hV hρ),
    map_mul, map_mul, evaluate_eq_iff.mpr (pull_X_at hp0.eq_of_nhds), eqT.evaluate] at he
  have hτ : p s.T = p X * p (tail s.T) := by
    have hh := near_tail (z := z) (V := s.T) (by rw [s.normal_zero])
    change Series.evaluate z s.T = _
    rw [hh.evaluate, map_mul]
  have hT : p T = p X * p (tail T) := by
    change Series.evaluate z T = _
    rw [(near_tail hp0).evaluate, map_mul]
  have htn : p (tail s.T) ≠ 0 := by
    intro e
    have hh := congrArg (coeff 0) e
    change coeff 0 (Series.evaluate z (tail s.T)) = coeff 0 (0 : ℂ⟦X⟧) at hh
    simp [coeff_evaluate, coeff_tail, s.normal_one] at hh
  apply evaluate_eq_iff.mp
  rw [map_mul]
  apply mul_left_cancel₀ (evaluate_X_ne_zero z)
  apply mul_left_cancel₀ htn
  change p (tail s.T) * (p X * (p (pull Z T (density Ω i)) * p (smoothJacobian Z T))) =
    p (tail s.T) * (p X * p (tail T))
  change p (tail s.T) = p (smoothJacobian Z T) * p (pull Z T (jacobian U V)) at hj
  change p T * p (pull Z T (jacobian U V)) = p s.T * p (pull Z T (density Ω i)) at he
  rw [hT, hτ] at he
  linear_combination -(p (smoothJacobian Z T)) * he - p X * p (tail T) * hj

theorem chart_form (harmonic : nabla d (readGlobal A) = 0) (i : g.Chart) :
    PreservesForm d (readGlobal A) (s.chartZ b i) (tail (s.chartT b i))
      (pull (s.chartZ b i) (s.chartT b i) (density Ω i)) i.U :=
  preservesForm_of_smoothJacobian (s.chartT_zero_near b i) (s.chartZ_kernel b i)
    (s.chartT_kernel b i) harmonic (s.chart_jacobian b i)

/-- The standard kernel coordinates give the smooth chart data on the actual
boundary, independently of any choices of local sections. -/
def toChartData (localStd : LocalStandard g Ω h μ B) (harmonic : nabla d (readGlobal A) = 0) :
    HarmonicChartData g Ω A where
  Z := s.chartZ localStd.1
  T := s.chartT localStd.1
  smoothZ := s.chartZ_smooth localStd.1
  smoothT := s.chartT_smooth localStd.1
  base := fun i _ ↦ s.chartZ0 localStd.1 i
  normal_zero := fun i _ ↦ s.chartT0 localStd.1 i
  normal_one := fun i _ ↦ s.chartT1 localStd.1 i
  kernelZ := s.chartZ_kernel localStd.1
  kernelT := s.chartT_kernel localStd.1
  form := s.chart_form localStd.1 harmonic
  transition := s.transition_all localStd.1 localStd

theorem toChartData_pull (localStd : LocalStandard g Ω h μ B)
    (harmonic : nabla d (readGlobal A) = 0) (i : g.Chart) {F : Series} (hF : hol i.U F) :
    sameOn i.U (pull ((s.toChartData localStd harmonic).Z i) ((s.toChartData localStd harmonic).T i)
      ((B i).act F)) (pull s.Z s.T F) :=
  fun _ hz ↦ s.chart_pull localStd.1 i hz (fun j ↦ (hF j).analyticAt (i.U.isOpen.mem_nhds hz))

end HarmonicStandardData

end EllipticNeighborhoods
