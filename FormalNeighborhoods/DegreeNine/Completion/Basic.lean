module

public import FormalNeighborhoods.DegreeNine.Completion.Defs
import FormalNeighborhoods.DegreeNine.Theta.Unary
import FormalNeighborhoods.Completion.Walls

/-!
# Uniqueness and differentiation on the conjugate diagonal

The anomaly is triangular in the height. At height two, positivity of the unary
theta sum at i gives a nonvanishing antiholomorphic derivative.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open Filter
open scoped Topology ComplexConjugate

private theorem anomaly_congr_below {τ u : ℂ} {x y : Levels} {m : ℕ} (k : Fin m)
    (h : ∀ a < m, x a = y a) : anomaly τ u x m k = anomaly τ u y m k := by
  dsimp only [anomaly]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a.val = 0
  · simp [ha]
  · rw [h a.val a.isLt, h (m - a.val) (by omega)]

private theorem anomaly_one (τ u : ℂ) (x : Levels) (k : Fin 1) :
    anomaly τ u x 1 k = 0 := by
  simp [anomaly]

/-- The locally uniform lower-end limit of a completed component implies convergence at every
fixed upper-half-plane period. -/
theorem IsCompletion.pointwise_limit {H : Family} (h : IsCompletion H)
    {τ : ℂ} (hτ : 0 < τ.im) (m : ℕ) (k : Fin m) :
    Tendsto (fun u ↦ H τ u m k) (comap Complex.im atBot) (𝓝 (g τ m k)) :=
  (h.limit m k {τ} (Set.singleton_subset_iff.mpr hτ) isCompact_singleton).tendsto_at (by simp)

/-- There is at most one completion with the prescribed holomorphic limit and
lower-variable differential equation. -/
theorem IsCompletion.unique {H G : Family} (hH : IsCompletion H) (hG : IsCompletion G) :
    H = G := by
  funext τ u
  by_cases hd : (τ,u) ∈ domain
  · obtain ⟨hτ, hu⟩ := hd
    change 0 < τ.im at hτ
    change u.im < 0 at hu
    funext m
    induction m using Nat.strongRecOn generalizing u with
    | ind m ih =>
      funext k
      apply sub_eq_zero.mp
      apply (FormalNeighborhoods.sub_eq_of_same_deriv (hH.pointwise_limit hτ m k)
        (hG.pointwise_limit hτ m k) ?_ u hu).trans (sub_self _)
      intro z hz
      have he := anomaly_congr_below (τ := τ) (u := z) k (fun a ha ↦ ih a ha z hz)
      exact ⟨_, hH.equation m τ z hτ hz k, he.symm ▸ hG.equation m τ z hτ hz k⟩
  · rw [hH.outside τ u hd, hG.outside τ u hd]

theorem unique_completion_of_exists (h : ∃ H, IsCompletion H) : ∃! H, IsCompletion H := by
  obtain ⟨H, hH⟩ := h
  exact ⟨H, hH, fun _ hG ↦ hG.unique hH⟩

theorem completed_spec_of_exists (h : ∃ H, IsCompletion H) : IsCompletion completed :=
  Classical.epsilon_spec h

theorem g_one (τ : ℂ) (hτ : 0 < τ.im) : g τ 1 = 1 := by
  funext k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  simp [g, walls, hτ, build, atIndex, seed]

/-- The height-one completed row is its holomorphic part on the product of half-planes. -/
theorem IsCompletion.one {H : Family} (h : IsCompletion H)
    {τ u : ℂ} (hτ : 0 < τ.im) (hu : u.im < 0) : H τ u 1 = g τ 1 := by
  funext k
  have he := FormalNeighborhoods.sub_eq_of_same_deriv (h.pointwise_limit hτ 1 k)
    (tendsto_const_nhds (x := (0 : ℂ))) (fun z hz ↦
      ⟨0, by simpa only [anomaly_one] using h.equation 1 τ z hτ hz k, hasDerivAt_const _ _⟩) u hu
  simpa using he

theorem first_level_of_completion (h : IsCompletion completed)
    (τ u : ℂ) (hτ : 0 < τ.im) (hu : u.im < 0) :
    completed τ u 1 = 1 ∧ g τ 1 = 1 :=
  ⟨(h.one hτ hu).trans (g_one τ hτ), g_one τ hτ⟩

private def conjugateGraph : ℂ →L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearMap.id ℝ ℂ).prod (Complex.conjCLE : ℂ →L[ℝ] ℂ)

private theorem conjugateGraph_antideriv (τ : ℂ) :
    TauCeti.conjWirtingerDeriv conjugateGraph τ 1 = (0, 1) := by
  rw [TauCeti.conjWirtingerDeriv_apply, conjugateGraph.hasFDerivAt.fderiv]
  ext <;> norm_num [conjugateGraph, smul_eq_mul, Complex.conjCLE_apply, Complex.I_mul_I]

/-- On the conjugate diagonal the lower-variable derivative becomes the antiholomorphic
Wirtinger derivative. -/
theorem diagonal_anomaly_of_completion (h : IsCompletion completed) (m : ℕ) :
    DiagonalEquation m := by
  intro τ hτ k
  have hu : (conj τ).im < 0 := by simpa using hτ
  let F : ℂ × ℂ → ℂ := fun p ↦ completed p.1 p.2 m k
  have hF : DifferentiableAt ℂ F (τ, conj τ) := (h.analytic m k (τ, conj τ) ⟨hτ, hu⟩).differentiableAt
  change TauCeti.conjWirtingerDeriv (F ∘ conjugateGraph) τ 1 = _
  rw [TauCeti.conjWirtingerDeriv_comp (g := conjugateGraph) hF conjugateGraph.differentiableAt,
    ContinuousLinearMap.comp_apply, conjugateGraph_antideriv]
  have hpartial := hF.hasFDerivAt.comp (conj τ) (hasFDerivAt_prodMk_right (𝕜 := ℂ) τ (conj τ))
  have hder := hpartial.hasDerivAt
  exact hder.unique (h.equation m τ (conj τ) hτ hu k)

/-- The conjugate-diagonal restriction of a two-variable holomorphic completion is real
analytic. -/
theorem analytic_diagonal_of_completion (h : IsCompletion completed) (m : ℕ) (k : Fin m) :
    AnalyticOnNhd ℝ (fun τ ↦ diagonal τ m k) UpperHalfPlane.upperHalfPlaneSet := by
  intro τ hτ
  have hu : (conj τ).im < 0 := by simpa using (show 0 < τ.im from hτ)
  have ha := (h.analytic m k (τ, conj τ) ⟨hτ, hu⟩).restrictScalars (𝕜 := ℝ)
  exact ha.compContinuousLinearMap (u := conjugateGraph)

private theorem kernel_I_re_pos :
    0 < (kernel Complex.I (0 : Fin 1) (0 : Fin 1) (0 : Fin (1+1))).re := by
  let f (l : ℤ) := Complex.exp ((-2 * Real.pi * (l : ℝ)^2 : ℝ) : ℂ)
  have hs : HasSum f (kernel Complex.I (0 : Fin 1) (0 : Fin 1) (0 : Fin (1+1))) := by
    refine (unary_theta Complex.I (by simp) (0 : Fin 1) (0 : Fin 1) (0 : Fin (1+1))).congr_fun ?_
    intro l
    norm_num [Int.modEq_one, f, Function.Periodic.qParam]
    congr 1
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [← hs.tsum_eq, Complex.re_tsum hs.summable]
  have hsum : Summable (fun l ↦ (f l).re) :=
    (Complex.reCLM.hasSum hs).summable
  have hbound := hsum.le_tsum (0 : ℤ) fun l _ ↦ by
    dsimp [f]
    rw [Complex.exp_ofReal_re]
    exact (Real.exp_pos _).le
  exact lt_of_lt_of_le (by simp [f]) hbound

/-- The diagonal anomaly at height two and reduced index zero is nonzero at `I`. -/
theorem anomaly_I_two_ne_zero (h : IsCompletion completed) :
    anomaly Complex.I (conj Complex.I) (diagonal Complex.I) 2 0 ≠ 0 := by
  have hkernel : kernel Complex.I (0 : Fin 1) (0 : Fin 1) (0 : Fin (1+1)) ≠ 0 := by
    intro he
    simpa [he] using kernel_I_re_pos
  have hx : diagonal Complex.I 1 = 1 :=
    (first_level_of_completion h Complex.I (conj Complex.I) (by simp) (by simp)).1
  have hY : (Complex.I - conj Complex.I) / (2 * Complex.I) = 1 := by
    rw [Complex.conj_I]
    field_simp
    ring
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [anomaly, hY]
  simp [Fin.sum_univ_two, pair, hx, hkernel, hπ, Real.sqrt_ne_zero'.mpr]

end DegreeNine
