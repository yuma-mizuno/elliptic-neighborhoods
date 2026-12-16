module

public import FormalNeighborhoods.Harmonic.Hamilton.Stability
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Compact convergence and a variable-input limit for transport from infinity. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set
open scoped Topology Interval

variable {B : HamiltonPath} {F G : entireSeries} {a b R C : ℝ} {m : ℕ}

/-- The integrated disc bounds of the Hamiltonian on sufficiently far vertical tails become
arbitrarily small at each order. -/
def HamiltonPath.SmallTail (B : HamiltonPath) : Prop :=
  ∀ (j : ℕ) (R : ℝ), 0 ≤ R → ∀ ε > 0, ∀ᶠ a : ℝ in atTop, ∀ b ≥ a,
    MassBound b a R ε (fun t ↦ coeff j (B.field t))

theorem HamiltonPath.SmallTail.bound (h : B.SmallTail) (m : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, PathBound m b a R ε B := by
  have e := eventually_all.mpr (fun j : Fin (m+1) ↦ h j.val R hR ε hε)
  filter_upwards [e] with a ha b hb j hj
  exact ha ⟨j,by omega⟩ b hb

theorem HamiltonPath.SmallTail.identity (h : B.SmallTail) (F : entireSeries) (m : ℕ)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, DiscBound m R ε (transport B b a F - F) := by
  obtain ⟨C,hC,hF⟩ := discBound_exists m (R+m) F
  obtain ⟨K,hK,hs⟩ := transport_stability m (show 0 ≤ C+1 by positivity)
  let δ := min 1 (ε / (K+1))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [h.bound m (show 0 ≤ R + ↑m by positivity) hδ] with a ha b hb
  have hA : PathBound m b a (R+m) (C+1) HamiltonPath.zero := by
    intro j _
    simp only [HamiltonPath.zero,map_zero]
    exact massBound_zero _ _ _ (by positivity)
  have he : PathBound m b a (R+m) δ (B.diff HamiltonPath.zero) := by
    intro j hj
    simp only [HamiltonPath.diff,HamiltonPath.zero,sub_zero]
    exact ha b hb j hj
  have hd : DiscBound m (R+m) δ (F-F) := by
    intro j _ z _
    simpa using hδ.le
  have H := (hs hδ.le ((ha b hb).mono le_rfl le_rfl
    ((min_le_left _ _).trans (by linarith : 1 ≤ C+1))) hA he
    (hF.mono le_rfl le_rfl (by linarith)) hd a right_mem_uIcc).2
  rw [transport_zero_path] at H
  refine H.mono le_rfl le_rfl ?_
  have e := (le_div_iff₀ (by positivity : 0 < K + 1)).mp (show δ ≤ ε / (K+1) from min_le_right _ _)
  nlinarith

theorem HamiltonPath.SmallTail.lipschitz (h : B.SmallTail) (y : ℝ) (m : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a : ℝ in atTop, ∀ {F G : entireSeries} {ε : ℝ}, 0 ≤ ε →
      DiscBound m (R+m+m) ε (F-G) → DiscBound m R (K*ε) (transport B a y F - transport B a y G) := by
  obtain ⟨a,ha⟩ := (h.bound m (by positivity : 0 ≤ R + ↑m + ↑m) zero_lt_one).exists
  obtain ⟨C,hC,hb⟩ := pathBound_exists m a y (R+m) B
  obtain ⟨K,hK,h1⟩ := transport_lipschitz m hC
  obtain ⟨L,hL,h2⟩ := transport_lipschitz m (show (0:ℝ) ≤ 1 by norm_num)
  refine ⟨K*L,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop a] with b hba F G ε hε hd
  have e := h1 (mul_nonneg hL.le hε) hb (h2 hε (ha b hba) hd)
  rwa [transport_trans, transport_trans, ← mul_assoc] at e

theorem HamiltonPath.SmallTail.cauchy (h : B.SmallTail) (y : ℝ) (F : entireSeries) (m : ℕ)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, DiscBound m R ε (transport B b y F - transport B a y F) := by
  obtain ⟨K,hK,hL⟩ := h.lipschitz y m hR
  filter_upwards [hL, h.identity F m (show 0 ≤ R+↑m+↑m by positivity)
    (div_pos hε hK)] with a ha he b hb
  have H := ha (div_pos hε hK).le (he b hb)
  rwa [transport_trans, mul_div_cancel₀ _ hK.ne'] at H

/-- Locally uniform convergence on base discs of the transverse coefficients through a given order.
-/
def TendsThrough (m : ℕ) (X : ℝ → entireSeries) (L : entireSeries) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∀ᶠ t : ℝ in atTop, DiscBound m R ε (X t - L)

theorem DiscBound.dist (h : DiscBound m R C (F - G)) {j : ℕ} (hj : j ≤ m)
    {z : ℂ} (hz : ‖z‖ ≤ R) : dist (coeff j F.val z) (coeff j G.val z) ≤ C := by
  simpa only [dist_eq_norm,Subalgebra.coe_sub,map_sub,Pi.sub_apply] using h j hj z hz

theorem locallyUniformly_of_discs {f : ℝ → ℂ → ℂ} {g : ℂ → ℂ}
    (h : ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∀ᶠ t in atTop, ∀ z : ℂ, ‖z‖ ≤ R → dist (f t z) (g z) ≤ ε) :
    TendstoLocallyUniformlyOn f g atTop univ := by
  apply tendstoLocallyUniformlyOn_univ.mpr
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one,?_⟩
  filter_upwards [h (‖x‖+1) (by positivity) (ε/2) (by positivity)] with t ht z hz
  rw [dist_comm]
  apply lt_of_le_of_lt (ht z ?_) (by linarith)
  rw [Metric.mem_ball,dist_eq_norm] at hz
  exact (norm_le_norm_sub_add z x).trans (by linarith)

theorem TendsThrough.locally {X : ℝ → entireSeries} {L : entireSeries}
    (h : TendsThrough m X L) {j : ℕ} (hj : j ≤ m) :
    TendstoLocallyUniformlyOn (fun t ↦ coeff j (X t).val) (coeff j L.val) atTop univ :=
  locallyUniformly_of_discs fun R hr ε he ↦ (h R hr ε he).mono fun _ ht _ hz ↦ ht.dist hj hz

theorem TendsThrough.point {X : ℝ → entireSeries} {L : entireSeries}
    (h : TendsThrough m X L) {j : ℕ} (hj : j ≤ m) (z : ℂ) :
    Tendsto (fun t ↦ coeff j (X t).val z) atTop (𝓝 (coeff j L.val z)) :=
  (h.locally hj).tendsto_at (mem_univ z)

theorem TendsThrough.deriv {X : ℝ → entireSeries} {L : entireSeries}
    (h : TendsThrough m X L) {j : ℕ} (hj : j ≤ m) (z : ℂ) :
    Tendsto (fun t ↦ _root_.deriv (coeff j (X t).val) z) atTop (𝓝 (_root_.deriv (coeff j L.val) z)) :=
  ((h.locally hj).deriv (Eventually.of_forall fun t w _ ↦
    ((X t).property j w).differentiableAt.differentiableWithinAt) isOpen_univ).tendsto_at (mem_univ z)

theorem HamiltonPath.SmallTail.limit_exists (h : B.SmallTail) (y : ℝ) (F : entireSeries) :
    ∃ L : entireSeries, ∀ m, TendsThrough m (fun t ↦ transport B t y F) L := by
  let f := fun j t ↦ coeff j (transport B t y F).val
  have hc (j : ℕ) (z : ℂ) : CauchySeq (fun t : ℝ ↦ f j t z) := by
    refine Metric.cauchySeq_iff.mpr (fun ε he ↦ ?_)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.cauchy y F j (norm_nonneg z)
      (show 0 < ε/2 by positivity))
    refine ⟨N,fun a ha b hb ↦ ?_⟩
    rcases le_total b a with hba | hab
    · exact lt_of_le_of_lt ((hN b hb a hba).dist le_rfl le_rfl) (by linarith)
    · rw [dist_comm]
      exact lt_of_le_of_lt ((hN a ha b hab).dist le_rfl le_rfl) (by linarith)
  choose g hg using fun j z ↦ cauchySeq_tendsto_of_complete (hc j z)
  have he (m : ℕ) (R : ℝ) (hr : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ a : ℝ in atTop, ∀ j ≤ m, ∀ z : ℂ, ‖z‖ ≤ R → dist (f j a z) (g j z) ≤ ε := by
    filter_upwards [h.cauchy y F m hr hε] with a ha j hj z hz
    rw [dist_comm]
    exact le_of_tendsto ((hg j z).dist tendsto_const_nhds)
      ((eventually_ge_atTop a).mono fun b hb ↦ (ha b hb).dist hj hz)
  have hd (j : ℕ) : Differentiable ℂ (g j) := by
    have hu := locallyUniformly_of_discs (f := f j) (g := g j)
      (fun R hr ε hε ↦ (he j R hr ε hε).mono fun _ ht ↦ ht j le_rfl)
    exact differentiableOn_univ.mp (hu.differentiableOn (Eventually.of_forall fun t z _ ↦
      ((transport B t y F).property j z).differentiableAt.differentiableWithinAt) isOpen_univ)
  refine ⟨⟨PowerSeries.mk g,?_⟩,?_⟩
  · intro j z
    rw [coeff_mk]
    exact (hd j).analyticAt z
  · intro m R hr ε hε
    filter_upwards [he m R hr ε hε] with a ha j hj z hz
    simpa only [Subalgebra.coe_sub,map_sub,coeff_mk,Pi.sub_apply,dist_eq_norm,f] using ha j hj z hz

/-- The limit of the vertical transport from the infinite end to the specified finite vertical
parameter. -/
def verticalLimit (h : B.SmallTail) (y : ℝ) (F : entireSeries) : entireSeries :=
  (h.limit_exists y F).choose

theorem vertical_limit (h : B.SmallTail) (y : ℝ) (F : entireSeries) (m : ℕ) :
    TendsThrough m (fun t ↦ transport B t y F) (verticalLimit h y F) :=
  (h.limit_exists y F).choose_spec m

theorem DiscBound.trans {L : entireSeries} {D : ℝ} (h : DiscBound m R C (F-G))
    (h' : DiscBound m R D (G-L)) : DiscBound m R (C+D) (F-L) := by
  intro j hj z hz
  rw [← sub_add_sub_cancel F G L, Subalgebra.coe_add, map_add, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (h j hj z hz) (h' j hj z hz))

theorem vertical_limit_moving (h : B.SmallTail) (y : ℝ) {X : ℝ → entireSeries}
    (hx : TendsThrough m X F) :
    TendsThrough m (fun t ↦ transport B t y (X t)) (verticalLimit h y F) := by
  intro R hR ε hε
  obtain ⟨K,hK,hL⟩ := h.lipschitz y m hR
  filter_upwards [hL, hx (R+m+m) (by positivity) (ε/2/K) (by positivity),
    vertical_limit h y F m R hR (ε/2) (by positivity)] with a ha h1 h2
  have H := (ha (by positivity : 0 ≤ ε/2/K) h1).trans h2
  rwa [mul_div_cancel₀ _ hK.ne',add_halves] at H

theorem TendsThrough.transport (B : HamiltonPath) (a b : ℝ) {X : ℝ → entireSeries}
    (hx : TendsThrough m X F) :
    TendsThrough m (fun t ↦ FormalNeighborhoods.transport B a b (X t))
      (FormalNeighborhoods.transport B a b F) := by
  intro R hR ε hε
  obtain ⟨C,hC,hb⟩ := pathBound_exists m a b (R+m) B
  obtain ⟨K,hK,hL⟩ := transport_lipschitz m hC
  filter_upwards [hx (R+m) (by positivity) (ε/K) (by positivity)] with t ht
  have e := hL (by positivity : 0 ≤ ε/K) hb ht
  rwa [mul_div_cancel₀ _ hK.ne'] at e

theorem TendsThrough.unique {X : ℝ → entireSeries}
    (h : TendsThrough m X F) (h' : TendsThrough m X G) :
    JetEq (m+1) F.val G.val :=
  fun _ hj ↦ funext fun z ↦ tendsto_nhds_unique
    (h.point (Nat.le_of_lt_succ hj) z) (h'.point (Nat.le_of_lt_succ hj) z)

theorem TendsThrough.const (m : ℕ) (F : entireSeries) :
    TendsThrough m (fun _ ↦ F) F := by
  intro R _ ε hε
  exact Eventually.of_forall fun _ _ _ _ _ ↦ by simpa using hε.le

theorem transport_order (B : HamiltonPath) (a t : ℝ) (F : entireSeries)
    (hF : JetEq m F.val 0) : JetEq (m+1) (transport B a t F).val F.val := by
  have H (a t : ℝ) (j : ℕ) (hj : j ≤ m) :
      coeff j (transport B a t F).val = coeff j F.val := by
    induction j using Nat.strong_induction_on generalizing t with
    | ind j ih =>
      funext z
      rw [coeff_transport_eq_integral]
      have he (r : ℝ) : coeff j (bracket (B.field r) (transport B a r F).val) z = 0 := by
        have h1 : JetEq 1 (B.field r) 0 := by
          intro k hk
          rw [show k = 0 by omega, B.positive,map_zero]
        have h2 : JetEq j (transport B a r F).val 0 := by
          intro k hk
          rw [ih k hk r (by omega), hF k (by omega)]
        rw [bracket_order h1 h2 j (by omega),map_zero,Pi.zero_apply]
      simp [he]
  exact fun j hj ↦ H a t j (Nat.le_of_lt_succ hj)

theorem verticalLimit_order (h : B.SmallTail) (y : ℝ) (F : entireSeries)
    (hF : JetEq m F.val 0) : JetEq (m+1) (verticalLimit h y F).val F.val := by
  intro j hj
  funext z
  apply tendsto_nhds_unique ((vertical_limit h y F m).point (Nat.le_of_lt_succ hj) z)
  simp_rw [transport_order B _ _ F hF j hj]
  exact tendsto_const_nhds

end FormalNeighborhoods
