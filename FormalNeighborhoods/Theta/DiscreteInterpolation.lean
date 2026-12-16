module

public import TauCeti.Analysis.Complex.Runge.Interpolation
import TauCeti.Analysis.Normed.Module.Exhaustion
import TauCeti.Analysis.Analytic.HermiteInterpolation
import TauCeti.Analysis.Complex.IteratedDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Holomorphic interpolation on a locally finite set

Finite-jet Runge approximation on a filled compact exhaustion interpolates successively
more points. A summable approximation error gives a holomorphic limit and convergence
of its jets.
-/

public section
noncomputable section
namespace FormalNeighborhoods

open Filter Set TauCeti
open scoped Topology

/-- Prescribe finitely many derivatives at each point of a locally finite subset of a plane domain. -/
theorem exists_holomorphic_discrete_interpolation {Ω S : Set ℂ} (hΩ : IsOpen Ω) (hS : S ⊆ Ω)
    (hfin : ∀ K ⊆ Ω, IsCompact K → (S ∩ K).Finite) (target : ℂ → ℂ) (order : ℂ → ℕ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧
      ∀ a ∈ S, ∀ k < order a, iteratedDeriv k f a = iteratedDeriv k target a := by
  classical
  let K := filledExhaustion Ω
  have hc (n : ℕ) : IsCompact (K n) := isCompact_filledExhaustion Ω n
  have hkΩ (n : ℕ) : K n ⊆ Ω := filledExhaustion_subset Ω n
  let nodes (n : ℕ) := (hfin (K n) (hkΩ n) (hc n)).toFinset
  have hnodes {n : ℕ} {a : ℂ} : a ∈ nodes n ↔ a ∈ S ∧ a ∈ K n := Set.Finite.mem_toFinset _
  let Spec (n : ℕ) (g : ℂ → ℂ) := DifferentiableOn ℂ g Ω ∧
    ∀ a ∈ nodes n, ∀ k < order a, iteratedDeriv k g a = iteratedDeriv k target a
  have hbase : ∃ g, Spec 0 g := by
    have h : AnalyticOnNhd ℂ target (∅ : Set ℂ) := by simp
    obtain ⟨p, _, _, _, _, _, _, hp⟩ :=
      h.exists_polynomial_sub_eq_prod_pow_mul_and_iteratedDeriv_eq (nodes 0) order
    exact ⟨p.eval, p.differentiable.differentiableOn, hp⟩
  have hstep (n : ℕ) (g : ℂ → ℂ) (hg : Spec n g) :
      ∃ g', Spec (n+1) g' ∧ ∀ z ∈ K n, ‖g z - g' z‖ ≤ (1/2 : ℝ)^n := by
    let T := (nodes (n+1) : Set ℂ) \ K n
    have hT : T.Finite := (nodes (n+1)).finite_toSet.sdiff
    obtain ⟨U, V, hU, hV, hKU, hTV, hUV⟩ :=
      normal_separation (hc n).isClosed hT.isClosed disjoint_sdiff_right
    let H : ℂ → ℂ := V.piecewise target g
    have hUg : EqOn H g U := fun z hz ↦ by
      simp [H, (Set.disjoint_left.mp hUV) hz]
    have hVtarget : EqOn H target V := fun z hz ↦ by simp [H, hz]
    obtain ⟨g', hg', hclose, hjet⟩ :=
      (hΩ.isFilledIn_filledExhaustion n).exists_differentiableOn_norm_sub_lt_and_iteratedDeriv_eq
        (hc n) (hkΩ n) (hU.inter hΩ)
        (fun z hz ↦ ⟨hKU hz, hkΩ n hz⟩)
        ((hg.1.mono inter_subset_right).congr (fun z hz ↦ hUg hz.1))
        (nodes (n+1)) (fun a ha ↦ hS (hnodes.mp ha).1) order
        (show 0 < (1/2 : ℝ)^n by positivity)
    refine ⟨g', ⟨hg', ?_⟩, fun z hz ↦ ?_⟩
    · intro a ha k hk
      rw [hjet a ha k hk]
      by_cases ha' : a ∈ K n
      · have he : H =ᶠ[𝓝 a] g := Filter.mem_of_superset (hU.mem_nhds (hKU ha')) (fun z hz ↦ hUg hz)
        exact (he.iteratedDeriv_eq k).trans (hg.2 a (hnodes.mpr ⟨(hnodes.mp ha).1, ha'⟩) k hk)
      · have he : H =ᶠ[𝓝 a] target :=
          Filter.mem_of_superset (hV.mem_nhds (hTV ⟨ha, ha'⟩)) (fun z hz ↦ hVtarget hz)
        exact he.iteratedDeriv_eq k
    · simpa only [hUg (hKU hz)] using (hclose z hz).le
  let g' : ∀ n : ℕ, {g // Spec n g} := Nat.rec
    ⟨Classical.choose hbase, Classical.choose_spec hbase⟩
    (fun n g ↦ ⟨Classical.choose (hstep n g.val g.property),
      (Classical.choose_spec (hstep n g.val g.property)).1⟩)
  let g (n : ℕ) := (g' n).val
  have hg (n : ℕ) : Spec n (g n) := (g' n).property
  have hclose (n : ℕ) (z : ℂ) (hz : z ∈ K n) : ‖g n z - g (n+1) z‖ ≤ (1/2 : ℝ)^n :=
    (Classical.choose_spec (hstep n (g' n).val (g' n).property)).2 z hz
  let u (n : ℕ) (z : ℂ) := g (n+1) z - g n z
  let f (z : ℂ) := (∑' n, u n z) + g 0 z
  have htel (n : ℕ) (z : ℂ) : ∑ i ∈ Finset.range n, u i z = g n z - g 0 z := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp only [u]; ring
  have huni (N : ℕ) : TendstoUniformlyOn g f atTop (K N) := by
    have hb : ∀ᶠ n in atTop, ∀ z ∈ K N, ‖u n z‖ ≤ (1/2 : ℝ)^n :=
      eventually_atTop.mpr ⟨N, fun n hn z hz ↦ by
        dsimp only [u]
        rw [norm_sub_rev]
        exact hclose n z (filledExhaustion_mono hn hz)⟩
    have ht := tendstoUniformlyOn_tsum_nat_eventually
      (summable_geometric_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)) hb
    rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
    intro ε hε
    filter_upwards [ht ε hε] with n hn z hz
    have he := hn z hz
    rw [htel, dist_eq_norm] at he
    rw [dist_eq_norm]
    have heq : f z - g n z = (∑' i, u i z) - (g n z - g 0 z) := by unfold f; ring
    rwa [heq]
  have hcover : ⋃ n, interior (K n) = Ω := by
    apply subset_antisymm
    · exact iUnion_subset fun n ↦ interior_subset.trans (hkΩ n)
    · intro z hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp ((hΩ.iUnion_filledExhaustion).symm ▸ hz)
      exact mem_iUnion.mpr ⟨n+1, filledExhaustion_subset_interior_succ Ω n hn⟩
  have hloc : TendstoLocallyUniformlyOn g f atTop Ω := by
    rw [← hcover]
    exact tendstoLocallyUniformlyOn_iUnion (fun _ ↦ isOpen_interior)
      (fun n ↦ ((huni n).mono interior_subset).tendstoLocallyUniformlyOn)
  have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (g n) Ω := Eventually.of_forall fun n ↦ (hg n).1
  refine ⟨f, hloc.differentiableOn hdiff hΩ, fun a ha k hk ↦ ?_⟩
  have hlim := ((hloc.iteratedDeriv hdiff hΩ k).tendsto_at (hS ha))
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hΩ.iUnion_filledExhaustion.symm ▸ hS ha)
  have he : (fun N ↦ iteratedDeriv k (g N) a) =ᶠ[atTop] fun _ ↦ iteratedDeriv k target a :=
    eventually_atTop.mpr ⟨n, fun N hN ↦ (hg N).2 a (hnodes.mpr ⟨ha, filledExhaustion_mono hN hn⟩) k hk⟩
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)

end FormalNeighborhoods