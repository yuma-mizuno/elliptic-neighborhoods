module

public import FormalNeighborhoods.Analysis.LinearMap
public import FormalNeighborhoods.Completion.Family
public import FormalNeighborhoods.Completion.Frame.Derivative

/-! Compact-uniform boundary values as joint limits, and stability under
finite interpolation in the initial conditions. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.WallFamily
open Filter Completion
open scoped Topology
variable {n r : ℕ} {F : WallFamily n r} {p : Parameters r}

/-- The product filter giving convergence to minus imaginary infinity in the lower parameter and to
the specified finite point in the remaining parameters. -/
def lowerEnd (p : Parameters r) : Filter (ℂ × Parameters r) :=
  comap Complex.im atBot ×ˢ 𝓝 p

theorem eventually_extended (hp : p ∈ F.domain) :
    ∀ᶠ q in lowerEnd p, (q.2,q.1) ∈ F.extendedDomain := by
  have h₁ : Tendsto Prod.fst (lowerEnd p) (comap Complex.im atBot) := tendsto_fst
  have h₂ : Tendsto Prod.snd (lowerEnd p) (𝓝 p) := tendsto_snd
  exact (h₂.eventually (F.isOpen.eventually_mem hp)).and
    ((tendsto_comap.comp h₁).eventually (eventually_lt_atBot _))

theorem hasLimit_iff {E : Type} [PseudoMetricSpace E] {H : Parameters r → ℂ → E}
    {f : Parameters r → E} (hf : ∀ p ∈ F.domain, ContinuousAt f p) :
    F.HasLimit H f ↔ ∀ p ∈ F.domain, Tendsto (fun q ↦ H q.2 q.1) (lowerEnd p) (𝓝 (f p)) := by
  unfold HasLimit
  rw [← tendstoLocallyUniformlyOn_iff_forall_isCompact F.isOpen,
    F.isOpen.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  refine forall₂_congr fun p hp ↦ ?_
  have h : Tendsto (fun q ↦ f q.2) (lowerEnd p) (𝓝 (f p)) := (hf p hp).tendsto.comp tendsto_snd
  exact ⟨fun he ↦ (tendsto_iff_of_dist (tendsto_uniformity_iff_dist_tendsto_zero.mp he)).mp h,
    fun he ↦ (h.prodMk_nhds he).mono_right (nhds_le_uniformity _)⟩

/-- A holomorphic function on the extended parameter domain with the stated simultaneous boundary
value at the lower end. -/
structure Boundary (F : WallFamily n r) (g : Input r → ℂ) (f : Parameters r → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g F.extendedDomain
  limit : ∀ p ∈ F.domain, Tendsto (fun q ↦ g (q.2,q.1)) (lowerEnd p) (𝓝 (f p))

namespace Boundary
variable {g g' : Input r → ℂ} {f f' : Parameters r → ℂ}

theorem const (a : ℂ) : F.Boundary (fun _ ↦ a) (fun _ ↦ a) :=
  ⟨analyticOnNhd_const, fun _ _ ↦ tendsto_const_nhds⟩

theorem mul (hg : F.Boundary g f) (hg' : F.Boundary g' f') :
    F.Boundary (fun q ↦ g q * g' q) (fun p ↦ f p * f' p) :=
  ⟨hg.analytic.mul hg'.analytic, fun p hp ↦ (hg.limit p hp).mul (hg'.limit _ hp)⟩

theorem sum {ι : Type} (s : Finset ι) {G : ι → Input r → ℂ} {H : ι → Parameters r → ℂ}
    (h : ∀ i, F.Boundary (G i) (H i)) :
    F.Boundary (fun q ↦ ∑ i ∈ s, G i q) (fun p ↦ ∑ i ∈ s, H i p) :=
  ⟨fun q hq ↦ Finset.analyticAt_fun_sum s fun i _ ↦ (h i).analytic q hq,
    fun p hp ↦ tendsto_finsetSum s fun i _ ↦ (h i).limit p hp⟩

theorem congr (hg : F.Boundary g f) (he : ∀ q ∈ F.extendedDomain, g q = g' q)
    (hf : ∀ p ∈ F.domain, f p = f' p) : F.Boundary g' f' := by
  refine ⟨fun q hq ↦ (hg.analytic q hq).congr ?_, fun p hp ↦ ?_⟩
  · filter_upwards [F.isOpen_extendedDomain.eventually_mem hq] with y hy
    exact he y hy
  · rw [← hf p hp]
    exact (hg.limit p hp).congr' ((eventually_extended hp).mono fun _ h ↦ he _ h)

theorem inverse_period (F : WallFamily n r) :
    F.Boundary (fun q ↦ (q.1.1 - q.2)⁻¹) (fun _ ↦ 0) := by
  constructor
  · intro q hq
    have hn : q.1.1 - q.2 ≠ 0 := sub_ne_zero.mpr fun e ↦ by
      have h := F.upper _ hq.1
      rw [e] at h
      exact (hq.2.trans h).false
    exact ((analyticAt_fst.comp analyticAt_fst).sub analyticAt_snd).inv hn
  · intro p _
    apply tendsto_inv₀_cobounded.comp
    apply tendsto_norm_atTop_iff_cobounded.mp
    have h₁ : Tendsto Prod.fst (lowerEnd p) (comap Complex.im atBot) := tendsto_fst
    have h₂ : Tendsto (fun q ↦ q.2.1.im) (lowerEnd p) (𝓝 p.1.im) :=
      (Complex.continuous_im.comp continuous_fst).continuousAt.tendsto.comp tendsto_snd
    refine tendsto_atTop_mono ?_ (h₂.add_atTop (tendsto_neg_atBot_atTop.comp
      (tendsto_comap.comp h₁)))
    intro q
    simpa only [Function.comp_apply, Complex.sub_im, ← sub_eq_add_neg] using
      (q.2.1 - q.1).im_le_norm

end Boundary

variable (F)

/-- The unique holomorphic completion of the given wall family. -/
def solved : Rows n r := (existsUnique_familyCompletion F).choose

theorem solved_spec : F.IsHolomorphicCompletion F.solved :=
  (existsUnique_familyCompletion F).choose_spec.1

theorem solved_eq (hp : p ∈ F.domain) :
    F.solved p = completion (d := F.data p hp) (F.walls p) :=
  (F.solved_spec.2.1 p hp).unique (completion_spec _)

theorem solved_boundary (m : ℕ) (k : Fin (n*m)) :
    F.Boundary (fun q ↦ F.solved q.1 q.2 m k) (fun p ↦ F.walls p m k) :=
  ⟨F.solved_spec.2.2.1 m k, (hasLimit_iff (fun p hp ↦ (F.holomorphic m k p hp).continuousAt)).mp
    (F.solved_spec.2.2.2 m k)⟩

/-- A sequence of directions in the theta rows of all transverse degrees. -/
abbrev Direction (n : ℕ) := (m : ℕ) → Fin (n*m) → ℂ

/-- Translate the wall family by a constant direction multiplied by the complex parameter `t`. -/
def shift (ξ : Direction n) (t : ℂ) : WallFamily n r where
  positive := F.positive
  domain := F.domain
  upper := F.upper
  isOpen := F.isOpen
  walls p := F.walls p + t • ξ
  holomorphic m k := (F.holomorphic m k).add analyticOnNhd_const

/-- The derivative of completion in a constant wall direction on the extended domain. -/
def tangent (ξ : Direction n) (q : Input r) : Direction n := by
  classical
  exact if hp : q.1 ∈ F.domain then jac (d := F.data q.1 hp) (F.walls q.1) q.2 ξ else 0

theorem tangent_eq (ξ : Direction n) (hp : p ∈ F.domain) (u : ℂ) :
    F.tangent ξ (p,u) = jac (d := F.data p hp) (F.walls p) u ξ :=
  dite_eq_left hp

theorem tangent_boundary (ξ : Direction n) (m : ℕ) (k : Fin (n*m)) :
    F.Boundary (fun q ↦ F.tangent ξ q m k) (fun _ ↦ ξ m k) := by
  have ha (i : ℕ) : F.Boundary (fun q ↦ (F.shift ξ (node i)).solved q.1 q.2 m k * slope m i)
      (fun p ↦ (F.walls p + node i • ξ) m k * slope m i) :=
    by
      have he := (F.shift ξ (node i)).solved_boundary m k
      exact Boundary.mul ⟨he.analytic,he.limit⟩ (Boundary.const _)
  apply (Boundary.sum (Finset.range (m+1)) ha).congr
  · rintro ⟨p,u⟩ ⟨hp,hu⟩
    dsimp only at hp hu ⊢
    erw [F.tangent_eq ξ hp, jac_samples (d := F.data p hp) (F.walls p) ξ hu k]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(F.shift ξ (node i)).solved_eq hp]
    rfl
  · exact fun p hp ↦ (initial_samples (d := F.data p hp) (F.walls p) ξ k).symm

end FormalNeighborhoods.WallFamily
