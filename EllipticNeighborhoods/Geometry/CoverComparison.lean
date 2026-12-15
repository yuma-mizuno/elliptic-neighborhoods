module

public import EllipticNeighborhoods.Geometry.CoverSections
public import EllipticNeighborhoods.Formal.Discrepancy
public import EllipticNeighborhoods.Walls.NormalForm
public import EllipticNeighborhoods.Walls.Step

/-! The integer-periodic and one-step descriptions of the standard coordinates. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open Series

variable {d : Data}

theorem exp_kappa_int_add (z : ℂ) (a : ℤ) :
    Complex.exp (kappa * (z + a)) = Complex.exp (kappa * z) := by
  rw [mul_add, Complex.exp_add, mul_comm kappa (a : ℂ), Complex.exp_intCast_mul,
    show Complex.exp kappa = 1 from Complex.exp_two_pi_mul_I, one_zpow, mul_one]

theorem iteratedDeriv_expBase (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (kappa * w)) z =
      kappa ^ n * Complex.exp (kappa * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ']
      have hd : deriv (fun w : ℂ ↦ Complex.exp (kappa * w)) =
          fun w ↦ kappa * Complex.exp (kappa * w) := by
        funext w
        simp [mul_comm]
      rw [hd, iteratedDeriv_const_mul_field, ih, pow_succ]
      ring

private theorem pull_C_independent (Z V W : Series) (f : ℂ → ℂ) :
    Series.pull Z V (C f) = Series.pull Z W (C f) := by
  ext m z
  simp only [Series.pull, coeff_mk, coeff_C]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hj : j = 0
  · subst j
    simp
  · simp [hj]

theorem pull_expBase_int_translate (Z V : Series) (a : ℤ) :
    Series.pull (Z + C (fun _ ↦ (a : ℂ))) V expBase = Series.pull Z V expBase := by
  ext m z
  have he : Z + C (fun _ ↦ (a : ℂ)) - C (coeff 0 (Z + C (fun _ ↦ (a : ℂ)))) =
      Z - C (coeff 0 Z) := by
    simp only [map_add, coeff_zero_C]
    ring
  simp only [Series.pull, coeff_mk]
  rw [he]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hj : j = 0
  · simp only [expBase, coeff_C, hj, ite_true, iteratedDeriv_expBase, map_add,
      Pi.add_apply, exp_kappa_int_add]
  · simp only [expBase, coeff_C, hj, ite_false, iteratedDeriv_const_zero, zero_div, zero_mul]

theorem agreeBelow_of_pull_expBase {Z Z' V V' : Series} {z : ℂ} {m : ℕ}
    (h0 : coeff 0 Z z = coeff 0 Z' z)
    (h : Series.AgreeBelow z m (Series.pull Z V expBase) (Series.pull Z' V' expBase)) :
    Series.AgreeBelow z m Z Z' := by
  rw [expBase, pull_C_independent Z V 0, pull_C_independent Z' V' 0] at h
  have he (m : ℕ) (h : Series.AgreeBelow z m (Series.pull Z 0 expBase)
      (Series.pull Z' 0 expBase)) : Series.AgreeBelow z m Z Z' := by
    induction m with
    | zero => exact fun j hj ↦ (Nat.not_lt_zero j hj).elim
    | succ m ih =>
        intro j hj
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
        · exact ih (h.mono (Nat.le_succ m)) j hj'
        by_cases hm' : j = 0
        · simpa only [hm'] using h0
        have hm : 0 < j := Nat.pos_of_ne_zero hm'
        have h₀ : coeff 0 (0 : Series) z = 0 := by simp
        have h' := Series.coeff_pull_diff hm (ih (h.mono (Nat.le_succ j)))
          (show Series.AgreeBelow z (j + 1) (0 : Series) 0 from fun _ _ ↦ rfl) h₀ expBase
        have hz' : coeff j (Series.pull Z 0 expBase) z =
            coeff j (Series.pull Z' 0 expBase) z := h j (Nat.lt_succ_self _)
        rw [hz', sub_self, eq_comm, mul_eq_zero] at h'
        apply sub_eq_zero.mp
        apply h'.resolve_left
        simpa only [expBase, coeff_zero_C, ← iteratedDeriv_one, iteratedDeriv_expBase, pow_one]
          using mul_ne_zero kappa_ne_zero (Complex.exp_ne_zero (kappa * coeff 0 Z' z))
  exact he m h

theorem sameAt_of_pull_expBase {Z Z' V V' : Series} {z : ℂ}
    (h0 : coeff 0 Z z = coeff 0 Z' z)
    (h : Series.sameAt z (Series.pull Z V expBase) (Series.pull Z' V' expBase)) :
    Series.sameAt z Z Z' :=
  fun m ↦ agreeBelow_of_pull_expBase h0 (fun j (_ : j < m + 1) ↦ h j) m (Nat.lt_succ_self m)

theorem ChartMap.coeff_zero_normal (B : ChartMap) : coeff 0 (X * B.R) = 0 := by
  simp

theorem ChartMap.act_X (B : ChartMap) : B.act X = X * B.R := by
  ext m z
  exact Series.pull_X_at (by simp [B.coeff_zero_normal]) m

theorem ChartMap.act_base (B : ChartMap) : B.act base = B.Z :=
  Series.pull_base_eq _ _

theorem ChartMap.act_base_add (B : ChartMap) (a : ℂ) :
    B.act (base + C (fun _ ↦ a)) = B.Z + C (fun _ ↦ a) := by
  ext m z
  have h := Series.pull_add_at (Z := B.Z) (V := X * B.R) (z := z)
    (F := base) (G := C (fun _ ↦ a)) ?_ ?_ m
  · rw [Series.pull_base_eq, Series.pull_scalar] at h
    exact h
  · intro j
    rw [base, coeff_C]
    split
    · exact analyticAt_id
    · exact analyticAt_const
  · intro j
    rw [coeff_C]
    split <;> exact analyticAt_const

private theorem coeff_zero_transition {H : Plane → Plane} {z w : ℂ}
    (hH : H (z, 0) = (w, 0)) :
    coeff 0 (Series.jet (fun q ↦ (H q).1)) z = w ∧
      coeff 0 (Series.jet (fun q ↦ (H q).2)) z = 0 := by
  simpa only [Series.jet, coeff_mk, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    using ⟨congrArg Prod.fst hH, congrArg Prod.snd hH⟩

theorem alongTransition_act_expBase {B : ChartMap} {U : Opens ℂ} {H : Plane → Plane}
    {z w : ℂ} (hw : w ∈ U) (hH : H (z, 0) = (w, 0))
    (hZ : hol U B.Z) (hR : hol U B.R) :
    sameAt z (alongTransition H (B.act expBase))
      (Series.pull (alongTransition H B.Z) (alongTransition H (X * B.R)) expBase) := by
  have hz := coeff_zero_transition hH
  apply Series.pull_comp_at
  · intro j
    rw [hz.1]
    exact (hZ j).analyticAt (U.isOpen.mem_nhds hw)
  · intro j
    rw [hz.1]
    cases j with
    | zero => rw [ChartMap.coeff_zero_normal]; exact analyticAt_const
    | succ j =>
        rw [coeff_succ_X_mul]
        exact (hR j).analyticAt (U.isOpen.mem_nhds hw)
  · rw [ChartMap.coeff_zero_normal]
  · exact hz.2
  · intro j
    rw [expBase, coeff_C]
    split
    · fun_prop
    · exact analyticAt_const

theorem Adapted.hol_act_expBase {g : BoundaryGerm d} {Ω : Volume g.S}
    {B : g.Chart → ChartMap} (hB : Adapted g Ω B) (i : g.Chart) :
    hol i.U ((B i).act expBase) := by
  intro m z hz
  have hZ (j : ℕ) : AnalyticAt ℂ (coeff j (B i).Z) z :=
    ((hB i).1 j).analyticAt (i.U.isOpen.mem_nhds hz)
  have hV (j : ℕ) : AnalyticAt ℂ (coeff j (X * (B i).R)) z := by
    cases j with
    | zero => rw [ChartMap.coeff_zero_normal]; exact analyticAt_const
    | succ j => rw [coeff_succ_X_mul]; exact ((hB i).2.1 j).analyticAt (i.U.isOpen.mem_nhds hz)
  have hf (j : ℕ) : AnalyticAt ℂ (coeff j expBase) (coeff 0 (B i).Z z) := by
    rw [expBase, coeff_C]
    split
    · fun_prop
    · exact analyticAt_const
  exact (Series.analytic_coeff_pull hZ hV hf m).differentiableAt.differentiableWithinAt

theorem Adapted.hol_normal {g : BoundaryGerm d} {Ω : Volume g.S}
    {B : g.Chart → ChartMap} (hB : Adapted g Ω B) (i : g.Chart) :
    hol i.U (X * (B i).R) := by
  intro m
  cases m with
  | zero => rw [ChartMap.coeff_zero_normal]; exact differentiableOn_const (c := (0 : ℂ))
  | succ m => rw [coeff_succ_X_mul]; exact (hB i).2.1 m

theorem LocalStandard.periodic_coords {g : BoundaryGerm d} {Ω : Volume g.S} {h : Walls d}
    {μ : ℝ} {B : g.Chart → ChartMap} (hB : LocalStandard g Ω h μ B)
    (i j : g.Chart) (a : ℤ) {z : ℂ} (hz : z ∈ i.U) (hw : d.shift (a, 0) z ∈ j.U) :
    sameAt z (alongTransition (change i j) (B j).Z) ((B i).Z + C (fun _ ↦ (a : ℂ))) ∧
    sameAt z (alongTransition (change i j) (X * (B j).R)) (X * (B i).R) := by
  constructor
  · intro m
    obtain ⟨ss, _, hss⟩ := hB.2 m
    have h := (hss i j a 0 z hz hw).1 m le_rfl
    simpa only [Function.iterate_zero, id_eq, ChartMap.act_base_add] using h
  · intro m
    obtain ⟨ss, _, hss⟩ := hB.2 m
    have h := (hss i j a 0 z hz hw).2 m le_rfl
    simpa only [Function.iterate_zero, id_eq, ChartMap.act_X] using h

theorem LocalStandard.periodic_expBase {g : BoundaryGerm d} {Ω : Volume g.S} {h : Walls d}
    {μ : ℝ} {B : g.Chart → ChartMap} (hB : LocalStandard g Ω h μ B)
    (i j : g.Chart) (a : ℤ) {z : ℂ} (hz : z ∈ i.U) (hw : d.shift (a, 0) z ∈ j.U) :
    sameAt z (alongTransition (change i j) ((B j).act expBase)) ((B i).act expBase) := by
  have h := hB.periodic_coords i j a hz hw
  have htrans := alongTransition_act_expBase hw (change_axis i j (a, 0) z hz hw)
    ((hB.1 j).1) ((hB.1 j).2.1)
  intro m
  rw [htrans m, ChartMap.act, ← pull_expBase_int_translate (B i).Z (X * (B i).R) a]
  exact (Series.AgreeBelow.pull (m := m + 1) (by omega)
    (fun k _ ↦ h.1 k) (fun k _ ↦ h.2 k) expBase) m (Nat.lt_succ_self _)

theorem LocalStandard.exists_coverSections {g : BoundaryGerm d} {Ω : Volume g.S} {h : Walls d}
    {μ : ℝ} {B : g.Chart → ChartMap} (hB : LocalStandard g Ω h μ B) (Cyl : CylinderCover g.S) :
    ∃ x v : ∀ z, Tower g.S (d.proj z), CoverSection Cyl x ∧ CoverSection Cyl v ∧
      (∀ i, Reads i x ((B i).act expBase) ∧ Reads i v (X * (B i).R)) := by
  obtain ⟨x, ⟨hx, hxr⟩, -⟩ := coverSection_of_analytic_series Cyl
    (fun i ↦ (B i).act expBase) (hB.1.hol_act_expBase) (fun i j z w hz hw hzw ↦ by
      obtain ⟨a, ha⟩ := (Cyl.fiber z w).mp hzw
      have hw' : d.shift (a, 0) z ∈ j.U := by simpa [Data.shift, ← ha] using hw
      exact fun m ↦ (hB.periodic_expBase i j a hz hw' m).symm)
  obtain ⟨v, ⟨hv, hvr⟩, -⟩ := coverSection_of_analytic_series Cyl
    (fun i ↦ X * (B i).R) (hB.1.hol_normal) (fun i j z w hz hw hzw ↦ by
      obtain ⟨a, ha⟩ := (Cyl.fiber z w).mp hzw
      have hw' : d.shift (a, 0) z ∈ j.U := by simpa [Data.shift, ← ha] using hw
      exact fun m ↦ ((hB.periodic_coords i j a hz hw').2 m).symm)
  exact ⟨x, v, hx, hv, fun i ↦ ⟨hxr i, hvr i⟩⟩

theorem GlobalStandard.periodic_coords {g : BoundaryGerm d} {Ω : Volume g.S} {Cyl : CylinderCover g.S}
    {h : Walls d} {μ : ℝ} {B : g.Chart → ChartMap} (hB : GlobalStandard g Ω Cyl h μ B)
    (i j : g.Chart) (a : ℤ) {z : ℂ} (hz : z ∈ i.U) (hw : d.shift (a, 0) z ∈ j.U) :
    sameAt z (alongTransition (change i j) (B j).Z) ((B i).Z + C (fun _ ↦ (a : ℂ))) ∧
    sameAt z (alongTransition (change i j) (X * (B j).R)) (X * (B i).R) := by
  obtain ⟨hA, x, v, hx, hv, hr, -⟩ := hB
  have htrans := alongTransition_act_expBase hw (change_axis i j (a, 0) z hz hw)
    ((hA j).1) ((hA j).2.1)
  have hexp := reads_transition hx i j (hA.hol_act_expBase i) (hA.hol_act_expBase j)
    (hr i).1 (hr j).1 a hz hw
  refine ⟨sameAt_of_pull_expBase (V := alongTransition (change i j) (X * (B j).R))
    (V' := X * (B i).R) ?_ ?_, ?_⟩
  · have hJ := ((hA j).2.2.1 _ hw).1
    have hI := ((hA i).2.2.1 z hz).1
    rw [alongTransition, Series.coeff_zero_pull, (coeff_zero_transition (change_axis i j _ z hz hw)).1,
      hJ, map_add, coeff_zero_C, Pi.add_apply, hI]
    simp [Data.shift]
  · intro m
    rw [pull_expBase_int_translate, ← htrans m]
    exact (hexp m).symm
  · exact fun m ↦ (reads_transition hv i j (hA.hol_normal i) (hA.hol_normal j)
      (hr i).2 (hr j).2 a hz hw m).symm

theorem entire_expBase : Entire expBase := by
  intro m z
  rw [expBase, coeff_C]
  split
  · fun_prop
  · exact analyticAt_const

private theorem std_act_comp (B : ChartMap) (h : Walls d) (ss : List ℚ)
    {F : Series} (hF : Entire F) (z : ℂ) :
    sameAt z (B.act (standardStep h ss F))
      (Series.pull (B.act (standardStep h ss base)) (B.act (standardStep h ss X)) F) := by
  rw [standardStep_substitution h ss hF]
  apply Series.pull_comp_at
  · exact fun j ↦ entire_standardStep h ss entire_base j _
  · exact fun j ↦ entire_standardStep h ss entire_X j _
  · have h' : coeff 0 (standardStep h ss X) = 0 := by
      funext w
      simp [coeff_zero_standardStep]
    rw [h']
  · simp [ChartMap.coeff_zero_normal]
  · exact fun j ↦ hF j _

private theorem lift_deck_shift {g : BoundaryGerm d} (Cyl : CylinderCover g.S) {z w : ℂ}
    (h : Cyl.lift w = Cyl.deck (Cyl.lift z)) :
    ∃ a : ℤ, w = d.shift (a, 1) z := by
  rw [Cyl.shift] at h
  obtain ⟨a, ha⟩ := (Cyl.fiber _ _).mp h.symm
  refine ⟨a, ha.trans ?_⟩
  simp [Data.shift, add_right_comm z d.τ]

theorem local_to_global {g : BoundaryGerm d} {Ω : Volume g.S} {h : Walls d} {μ : ℝ}
    {B : g.Chart → ChartMap} (Cyl : CylinderCover g.S) (hB : LocalStandard g Ω h μ B) :
    GlobalStandard g Ω Cyl h μ B := by
  obtain ⟨x, v, hx, hv, hr⟩ := hB.exists_coverSections Cyl
  refine ⟨hB.1, x, v, hx, hv, hr, fun M ↦ ?_⟩
  obtain ⟨ss, hs, hss⟩ := hB.2 M
  refine ⟨ss, hs, fun i j z w hz hzw hw F hF ↦ ?_⟩
  obtain ⟨a, rfl⟩ := lift_deck_shift Cyl hzw
  have hl := hss i j a 1 z hz hw
  simp only [Function.iterate_one] at hl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
  rcases hF with rfl | rfl
  · have hcomp := alongTransition_act_expBase hw (change_axis i j (a, 1) z hz hw)
      ((hB.1 j).1) ((hB.1 j).2.1)
    have hstep := std_act_comp (B i) h ss entire_expBase z
    have hcoord : Series.AgreeBelow z (M + 1) (alongTransition (change i j) (B j).Z)
        ((B i).act (standardStep h ss base) + C (fun _ ↦ (a : ℂ))) := by
      rw [← Series.pull_scalar (B i).Z (X * (B i).R) (a : ℂ)]
      simp only [ChartMap.act]
      have hbase := entire_standardStep h ss entire_base
      intro k hk
      rw [← Series.pull_add_at (fun r ↦ hbase r _) (F := standardStep h ss base)
        (G := C (fun _ ↦ (a : ℂ))) (by
          intro r
          rw [coeff_C]
          split <;> exact analyticAt_const) k]
      rw [← standardStep_base_add]
      exact hl.1 k (Nat.lt_succ_iff.mp hk)
    intro m hm
    rw [hcomp m, hstep m, ← pull_expBase_int_translate ((B i).act (standardStep h ss base))
      ((B i).act (standardStep h ss X)) a]
    exact (hcoord.pull (by omega) (fun k hk ↦ hl.2 k (Nat.lt_succ_iff.mp hk)) expBase)
      m (Nat.lt_succ_iff.mpr hm)
  · rw [ChartMap.act_X]
    exact hl.2

theorem GlobalStandard.one_step_coords {g : BoundaryGerm d} {Ω : Volume g.S}
    {Cyl : CylinderCover g.S} {h : Walls d} {μ : ℝ} {B : g.Chart → ChartMap}
    (hB : GlobalStandard g Ω Cyl h μ B) (M : ℕ) :
    ∃ ss : List ℚ, IsSlopeList d μ M ss ∧
      ∀ (i j : g.Chart) (a : ℤ) (z : ℂ),
        z ∈ i.U → d.shift (a, 1) z ∈ j.U →
        agreesThrough M z (alongTransition (change i j) (B j).Z)
          ((B i).act (standardStep h ss (base + C (fun _ ↦ (a : ℂ))))) ∧
        agreesThrough M z (alongTransition (change i j) (X * (B j).R))
          ((B i).act (standardStep h ss X)) := by
  obtain ⟨hA, x, v, hx, hv, hr, hsteps⟩ := hB
  obtain ⟨ss, hs, hss⟩ := hsteps M
  refine ⟨ss, hs, fun i j a z hz hw ↦ ?_⟩
  have hL : Cyl.lift (d.shift (a, 1) z) = Cyl.deck (Cyl.lift z) := by
    rw [Cyl.shift]
    exact ((Cyl.fiber _ _).mpr ⟨a, by simp [Data.shift, add_right_comm z]⟩).symm
  have hX := hss i j z _ hz hL hw X (by simp)
  refine ⟨?_, ?_⟩
  · have hcomp := alongTransition_act_expBase hw (change_axis i j (a, 1) z hz hw)
      ((hA j).1) ((hA j).2.1)
    have hstep := std_act_comp (B i) h ss entire_expBase z
    have hexp := hss i j z _ hz hL hw expBase (by simp)
    let P := alongTransition (change i j) (B j).Z
    let Q := alongTransition (change i j) (X * (B j).R)
    let R := (B i).act (standardStep h ss base)
    let V := (B i).act (standardStep h ss X)
    have he : Series.AgreeBelow z (M + 1)
        (Series.pull P Q expBase) (Series.pull (R + C (fun _ : ℂ ↦ (a : ℂ))) V expBase) := by
      intro k hk
      rw [pull_expBase_int_translate, ← hcomp k, ← hstep k]
      exact hexp k (Nat.lt_succ_iff.mp hk)
    have h0 : coeff 0 P z = coeff 0 (R + C (fun _ : ℂ ↦ (a : ℂ))) z := by
      have hJ := ((hA j).2.2.1 _ hw).1
      have hI := ((hA i).2.2.1 z hz).1
      change coeff 0 (alongTransition (change i j) (B j).Z) z =
        coeff 0 (Series.pull (B i).Z (X * (B i).R) (standardStep h ss base) + C (fun _ : ℂ ↦ (a : ℂ))) z
      rw [alongTransition, Series.coeff_zero_pull, (coeff_zero_transition (change_axis i j _ z hz hw)).1,
        hJ, map_add, coeff_zero_C, Pi.add_apply, Series.coeff_zero_pull, hI, coeff_zero_standardStep,
        base, coeff_zero_C]
      simp [Data.shift, add_right_comm z]
    have hc := agreeBelow_of_pull_expBase h0 he
    intro k hk
    rw [standardStep_base_add, ChartMap.act, Series.pull_add_at
      (fun r ↦ entire_standardStep h ss entire_base r _) (by
        intro r; rw [coeff_C]; split <;> exact analyticAt_const), Series.pull_scalar]
    exact hc k (Nat.lt_succ_iff.mpr hk)
  · rw [ChartMap.act_X] at hX
    exact hX

private theorem analyticAt_jet_coeff {f : Plane → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (z, 0)) (m : ℕ) :
    AnalyticAt ℂ (coeff m (Series.jet f)) z := by
  rw [Series.jet, coeff_mk]
  exact (hf.curry_left_iteratedDeriv_snd m).div analyticAt_const (by positivity)

private theorem jet_sameAt_of_eventuallyEq {f g : Plane → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝 (z, 0)] g) : sameAt z (Series.jet f) (Series.jet g) := by
  have hc : Tendsto (fun v : ℂ ↦ (z, v)) (𝓝 0) (𝓝 (z, 0)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have h' : (fun v ↦ f (z, v)) =ᶠ[𝓝 0] (fun v ↦ g (z, v)) := hc.eventually h
  intro m
  rw [Series.jet, Series.jet, coeff_mk, coeff_mk, h'.iteratedDeriv_eq]

private theorem alongTransition_comp_patches {S : Surface d}
    (i j k : Patch S) (l l' : ℤ × ℤ) {z : ℂ} (hi : z ∈ i.U)
    (hj : d.shift l z ∈ j.U) (hk : d.shift l' (d.shift l z) ∈ k.U)
    (F : Series) (hF : hol k.U F) :
    sameAt z (alongTransition (change i j) (alongTransition (change j k) F))
      (alongTransition (change i k) F) := by
  let w := d.shift l z
  let H := change i j
  let G := change j k
  let K := change i k
  let Zh := Series.jet (fun q ↦ (H q).1)
  let Vh := Series.jet (fun q ↦ (H q).2)
  let Zg := Series.jet (fun q ↦ (G q).1)
  let Vg := Series.jet (fun q ↦ (G q).2)
  have hH : H (z, 0) = (w, 0) := change_axis i j l z hi hj
  have hG : G (w, 0) = (d.shift l' w, 0) := change_axis j k l' w hj hk
  have hZa := (coeff_zero_transition hH).1
  have hVh := (coeff_zero_transition hH).2
  have hGa : AnalyticAt ℂ G (w, 0) := change_analytic j k l' w hj hk
  have hz : ∀ m, AnalyticAt ℂ (coeff m Zg) (coeff 0 Zh z) := by
    change ∀ m, AnalyticAt ℂ (coeff m Zg) (coeff 0 (Series.jet (fun q ↦ (H q).1)) z)
    rw [hZa]
    exact fun m ↦ analyticAt_jet_coeff (analyticAt_fst.comp hGa) m
  have hv : ∀ m, AnalyticAt ℂ (coeff m Vg) (coeff 0 Zh z) := by
    change ∀ m, AnalyticAt ℂ (coeff m Vg) (coeff 0 (Series.jet (fun q ↦ (H q).1)) z)
    rw [hZa]
    exact fun m ↦ analyticAt_jet_coeff (analyticAt_snd.comp hGa) m
  have ht : coeff 0 Vg =ᶠ[𝓝 (coeff 0 Zh z)] 0 := by
    change coeff 0 Vg =ᶠ[𝓝 (coeff 0 (Series.jet (fun q ↦ (H q).1)) z)] 0
    rw [hZa]
    have hc : Continuous (d.shift l') := by unfold Data.shift; fun_prop
    filter_upwards [j.U.isOpen.eventually_mem hj, hc.continuousAt.eventually (k.U.isOpen.eventually_mem hk)]
      with u hu hu'
    exact (coeff_zero_transition (change_axis j k l' u hu hu')).2
  have hf : ∀ m, AnalyticAt ℂ (coeff m F) (coeff 0 Zg (coeff 0 Zh z)) := by
    change ∀ m, AnalyticAt ℂ (coeff m F)
      (coeff 0 (Series.jet (fun q ↦ (G q).1)) (coeff 0 (Series.jet (fun q ↦ (H q).1)) z))
    rw [hZa, (coeff_zero_transition hG).1]
    exact fun m ↦ (hF m).analyticAt (k.U.isOpen.mem_nhds hk)
  have hcomp := Series.pull_comp_at hz hv ht hVh hf
  have hEq : G ∘ H =ᶠ[𝓝 (z, 0)] K := by
    exact (change_inverse_near i j l hi hj).mono fun q hq ↦ congrArg k.e hq
  have hZ : sameAt z (Series.pull Zh Vh Zg) (Series.jet (fun q ↦ (K q).1)) := by
    intro m
    have h₁ := jet_comp_alongTransition (analyticAt_fst.comp hGa) (change_analytic i j l z hi hj) hH m
    have h₂ := jet_sameAt_of_eventuallyEq (hEq.fun_comp Prod.fst) m
    exact h₁.symm.trans h₂
  have hV : sameAt z (Series.pull Zh Vh Vg) (Series.jet (fun q ↦ (K q).2)) := by
    intro m
    have h₁ := jet_comp_alongTransition (analyticAt_snd.comp hGa) (change_analytic i j l z hi hj) hH m
    have h₂ := jet_sameAt_of_eventuallyEq (hEq.fun_comp Prod.snd) m
    exact h₁.symm.trans h₂
  intro m
  exact (hcomp m).trans ((Series.AgreeBelow.pull (m := m + 1) (by omega)
    (fun j _ ↦ hZ j) (fun j _ ↦ hV j) F) m (Nat.lt_succ_self _))

private theorem std_iterate_act_comp (B : ChartMap) (h : Walls d) (ss : List ℚ) (b : ℕ)
    {F : Series} (hF : Entire F) (z : ℂ) :
    sameAt z (B.act ((standardStep h ss)^[b] F))
      (Series.pull (B.act ((standardStep h ss)^[b] base)) (B.act ((standardStep h ss)^[b] X)) F) := by
  rw [standardIterate_substitution h ss b hF]
  apply Series.pull_comp_at
  · exact fun j ↦ entire_standardIterate h ss b entire_base j _
  · exact fun j ↦ entire_standardIterate h ss b entire_X j _
  · have h' : coeff 0 ((standardStep h ss)^[b] X) = 0 := by
      funext w
      simp [coeff_zero_standardIterate]
    rw [h']
  · simp [ChartMap.coeff_zero_normal]
  · exact fun j ↦ hF j _

private theorem alongTransition_agreesThrough {M : ℕ} {H : Plane → Plane} {z w : ℂ}
    {F G : Series} (hH : H (z, 0) = (w, 0))
    (h : ∀ᶠ u in 𝓝 w, agreesThrough M u F G) :
    agreesThrough M z (alongTransition H F) (alongTransition H G) := by
  intro m hm
  apply Series.coeff_pull_congr
  intro j hj
  rw [(coeff_zero_transition hH).1]
  exact h.mono fun _ hu ↦ hu j (hj.trans hm)

private theorem alongTransition_act_iterate {g : BoundaryGerm d} {Ω : Volume g.S}
    {B : g.Chart → ChartMap} (hB : Adapted g Ω B) (h : Walls d) (ss : List ℚ) (M b : ℕ)
    {i j : g.Chart} {z : ℂ} (w : ℂ) (hw : w ∈ j.U)
    (hH : change i j (z, 0) = (w, 0))
    (hZ : agreesThrough M z (alongTransition (change i j) (B j).Z)
      ((B i).act ((standardStep h ss)^[b] base)))
    (hV : agreesThrough M z (alongTransition (change i j) (X * (B j).R))
      ((B i).act ((standardStep h ss)^[b] X)))
    {F : Series} (hF : Entire F) :
    agreesThrough M z (alongTransition (change i j) ((B j).act F))
      ((B i).act ((standardStep h ss)^[b] F)) := by
  have h₀ := coeff_zero_transition hH
  have he : sameAt z (alongTransition (change i j) ((B j).act F))
      (Series.pull (alongTransition (change i j) (B j).Z)
        (alongTransition (change i j) (X * (B j).R)) F) := by
    apply Series.pull_comp_at
    · intro k
      rw [h₀.1]
      exact ((hB j).1 k).analyticAt (j.U.isOpen.mem_nhds hw)
    · intro k
      rw [h₀.1]
      exact (hB.hol_normal j k).analyticAt (j.U.isOpen.mem_nhds hw)
    · rw [ChartMap.coeff_zero_normal]
    · exact h₀.2
    · exact fun k ↦ hF k _
  intro m hm
  rw [he m, std_iterate_act_comp (B i) h ss b hF z m]
  exact (Series.AgreeBelow.pull (m := M + 1) (by omega)
    (fun j hj ↦ hZ j (Nat.lt_succ_iff.mp hj)) (fun j hj ↦ hV j (Nat.lt_succ_iff.mp hj)) F)
    m (Nat.lt_succ_iff.mpr hm)

/-- The chart relations for integer moves and a single deck step imply all forward
deck relations, with the same finite slope list. -/
theorem iterate_coords_of_zero_one {g : BoundaryGerm d} {Ω : Volume g.S}
    {B : g.Chart → ChartMap} (hB : Adapted g Ω B) (h : Walls d) (ss : List ℚ) (M : ℕ)
    (hzero : ∀ (i j : g.Chart) (a : ℤ) (z : ℂ), z ∈ i.U → d.shift (a, 0) z ∈ j.U →
      agreesThrough M z (alongTransition (change i j) (B j).Z)
        ((B i).act (base + C (fun _ ↦ (a : ℂ)))) ∧
      agreesThrough M z (alongTransition (change i j) (X * (B j).R)) ((B i).act X))
    (hone : ∀ (i j : g.Chart) (a : ℤ) (z : ℂ), z ∈ i.U → d.shift (a, 1) z ∈ j.U →
      agreesThrough M z (alongTransition (change i j) (B j).Z)
        ((B i).act (standardStep h ss (base + C (fun _ ↦ (a : ℂ))))) ∧
      agreesThrough M z (alongTransition (change i j) (X * (B j).R))
        ((B i).act (standardStep h ss X))) :
    ∀ (b : ℕ) (i j : g.Chart) (a : ℤ) (z : ℂ), z ∈ i.U → d.shift (a, b) z ∈ j.U →
      agreesThrough M z (alongTransition (change i j) (B j).Z)
        ((B i).act ((standardStep h ss)^[b] (base + C (fun _ ↦ (a : ℂ))))) ∧
      agreesThrough M z (alongTransition (change i j) (X * (B j).R))
        ((B i).act ((standardStep h ss)^[b] X)) := by
  intro b
  induction b with
  | zero =>
      intro i j a z hz hw
      simpa only [Function.iterate_zero, id_eq, Int.natCast_zero] using hzero i j a z hz hw
  | succ b ih =>
      intro i j a z hz hw
      let u := d.shift (0, b) z
      obtain ⟨k, hk⟩ := patch_cover g.S u
      have hzu : change i k (z, 0) = (u, 0) := change_axis i k (0, b) z hz hk
      have huw : d.shift (a, 1) u = d.shift (a, b + 1) z := by
        simp only [u, Data.shift, Int.cast_zero, add_zero, Int.cast_one, one_mul]
        push_cast
        ring
      have huj : d.shift (a, 1) u ∈ j.U := huw ▸ hw
      have hI := ih i k 0 z hz hk
      simp only [Int.cast_zero, show (C (fun _ : ℂ ↦ (0 : ℂ)) : Series) = 0 from map_zero C,
        add_zero] at hI
      have hc : Continuous (d.shift (a, 1)) := by unfold Data.shift; fun_prop
      have hne := (k.U.isOpen.eventually_mem hk).and
        (hc.continuousAt.eventually (j.U.isOpen.eventually_mem huj))
      constructor
      · have hcomp := alongTransition_comp_patches i k j (0, b) (a, 1) hz hk huj _ (hB j).1
        have hmid := alongTransition_agreesThrough hzu
          (hne.mono fun y hy ↦ (hone k j a y hy.1 hy.2).1)
        have hscalar : Entire (C (fun _ : ℂ ↦ (a : ℂ))) := by
          intro j z
          rw [coeff_C]
          split <;> exact analyticAt_const
        have hF := entire_standardStep h ss (entire_base.add hscalar)
        have hout := alongTransition_act_iterate hB h ss M b u hk hzu hI.1 hI.2 hF
        intro m hm
        rw [← hcomp m, hmid m hm, hout m hm, Function.iterate_succ_apply]
      · have hcomp := alongTransition_comp_patches i k j (0, b) (a, 1) hz hk huj _
          (hB.hol_normal j)
        have hmid := alongTransition_agreesThrough hzu
          (hne.mono fun y hy ↦ (hone k j a y hy.1 hy.2).2)
        have hout := alongTransition_act_iterate hB h ss M b u hk hzu hI.1 hI.2
          (entire_standardStep h ss entire_X)
        intro m hm
        rw [← hcomp m, hmid m hm, hout m hm, Function.iterate_succ_apply]

theorem global_to_local {g : BoundaryGerm d} {Ω : Volume g.S} {Cyl : CylinderCover g.S}
    {h : Walls d} {μ : ℝ} {B : g.Chart → ChartMap} (hB : GlobalStandard g Ω Cyl h μ B) :
    LocalStandard g Ω h μ B := by
  refine ⟨hB.1, fun M ↦ ?_⟩
  obtain ⟨ss, hs, hss⟩ := hB.one_step_coords M
  refine ⟨ss, hs, fun i j a b z hz hw ↦ iterate_coords_of_zero_one hB.1 h ss M ?_ hss b i j a z hz hw⟩
  intro i j a z hz hw
  rw [ChartMap.act_base_add, ChartMap.act_X]
  obtain ⟨h₁, h₂⟩ := hB.periodic_coords i j a hz hw
  exact ⟨fun k _ ↦ h₁ k, fun k _ ↦ h₂ k⟩

end EllipticNeighborhoods
