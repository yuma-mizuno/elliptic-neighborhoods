module

public import FormalNeighborhoods.DegreeNine.Analytic.Polars
public import FormalNeighborhoods.DegreeNine.Theta.BracketSpan
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Holomorphic dependence of the reconstructed wall rows

Theta bracket coefficients and polar obstructions depend holomorphically on
the period. The bracket spanning property makes the determining row systems
nonsingular locally, so the reconstructed wall entries are holomorphic.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods PowerSeries Filter Matrix
open scoped Topology

private theorem finite_bracket_tests {τ : ℂ} (hτ : 0 < τ.im) (m : ℕ) (hm : 2 ≤ m)
    (span : BracketsSpan τ) :
    ∃ (N : ℕ) (B : Fin N → Sections τ m),
      (∀ j, B j ∈ bracketSet τ m) ∧ Submodule.span ℂ (Set.range B) = ⊤ := by
  let : Module.Finite ℂ (Sections τ m) :=
    Module.Finite.of_basis (TauCeti.thetaSectionsBasis (by omega : 0 < 9*m) hτ 0 0)
  have hg : (Submodule.span ℂ (bracketSet τ m)).FG := by
    rw [span m hm]
    exact Module.Finite.fg_top
  obtain ⟨s, hsub, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (bracketSet τ m)).mp hg
  let e := Fintype.equivFin {u // u ∈ s}
  let B (i : Fin (Fintype.card {u // u ∈ s})) := (e.symm i).val
  have hB : Set.range B = ↑s := by
    ext u
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e.symm j).property,
      fun h ↦ ⟨e ⟨u,h⟩, congrArg Subtype.val (e.symm_apply_apply ⟨u,h⟩)⟩⟩
  exact ⟨_, B, fun j ↦ hsub (hB ▸ Set.mem_range_self j), hB ▸ (hs.symm.trans (span m hm))⟩

private def thetaArray {τ : ℂ} (hτ : 0 < τ.im) {a : ℕ} (ha : 0 < a) (f : Sections τ a)
    (t z : ℂ) : ℂ :=
  let B := TauCeti.thetaSectionsBasis (Nat.mul_pos (by decide : 0 < 9) ha) hτ 0 0
  ∑ j : Fin (9*a), ((B.repr f j) / gaussian τ (9*a) j.val) *
    (gaussian t (9*a) j.val * TauCeti.characteristicTheta (9*a) t 0 0 j.val z)

private theorem thetaArray_base {τ : ℂ} (hτ : 0 < τ.im) {a : ℕ} (ha : 0 < a) (f : Sections τ a) :
    thetaArray hτ ha f τ = f.val := by
  let B := TauCeti.thetaSectionsBasis (Nat.mul_pos (by decide : 0 < 9) ha) hτ 0 0
  funext z
  have h := congrFun (congrArg Subtype.val (B.sum_repr f)) z
  rw [← h]
  simp only [thetaArray, B, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, TauCeti.thetaSectionsBasis_apply, ← mul_assoc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hg : gaussian τ (9*a) j.val ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [div_mul_cancel₀ _ hg]

private theorem thetaArray_mem {τ : ℂ} (hτ : 0 < τ.im) {a : ℕ} (ha : 0 < a) (f : Sections τ a)
    (t : ℂ) : thetaArray hτ ha f t ∈ Sections t a := by
  let B := TauCeti.thetaSectionsBasis (Nat.mul_pos (by decide : 0 < 9) ha) hτ 0 0
  have he : thetaArray hτ ha f t = ∑ j : Fin (9*a), (B.repr f j / gaussian τ (9*a) j.val *
      gaussian t (9*a) j.val) • TauCeti.characteristicTheta (9*a) t 0 0 j.val := by
    funext z
    simp only [thetaArray, B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [he]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (TauCeti.characteristicTheta_mem_thetaSections _ _ _ _ _)

private theorem thetaArray_analyticAt {τ : ℂ} (hτ : 0 < τ.im) {a : ℕ} (ha : 0 < a)
    (f : Sections τ a) {t : ℂ} (ht : 0 < t.im) (z : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ thetaArray hτ ha f p.1 p.2) (t,z) := by
  have hn := Nat.mul_pos (by decide : 0 < 9) ha
  let B := TauCeti.thetaSectionsBasis hn hτ 0 0
  let term (j : Fin (9*a)) (p : ℂ × ℂ) :=
    (B.repr f j / gaussian τ (9*a) j.val) * (gaussian p.1 (9*a) j.val *
      TauCeti.characteristicTheta (9*a) p.1 0 0 j.val p.2)
  have h (j : Fin (9*a)) : AnalyticAt ℂ (term j) (t,z) :=
    analyticAt_const.mul (thetaFunction_analyticAt (9*a) hn j ht)
  exact (Finset.analyticAt_sum Finset.univ fun j _ ↦ h j).congr
    (Filter.Eventually.of_forall fun p ↦ by simp only [Finset.sum_apply, thetaArray, term, B])

private theorem twistedFourierCoeff_analyticAt {F : ℂ → ℂ → ℂ} {τ : ℂ}
    (hF : ∀ z, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ F p.1 p.2) (τ,z)) (j : ℤ) :
    AnalyticAt ℂ (fun t ↦ TauCeti.twistedFourierCoeff 0 (F t) j) τ := by
  let Q (p : ℂ × ℂ) := Complex.exp (-2 * Real.pi * Complex.I * ((j : ℂ) + (0 : ℝ)) * p.2) * F p.1 p.2
  have hQ (z : ℂ) : AnalyticAt ℂ Q (τ,z) := by
    exact (by
      have h := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (τ,z))
      exact ((analyticAt_const.mul h).cexp).mul (hF z))
  simpa only [TauCeti.twistedFourierCoeff_eq_integral, Q] using
    (analyticAt_period_integral hQ)

/-- The theta-coordinate functional pairs its vector with the first Fourier coefficient in each
residue class, divided by the corresponding Gaussian. -/
theorem value_apply_fourier (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ)
    (x : Vec (9*m)) (f : Sections τ m) :
    value τ hτ m x f = ∑ j : Fin (9*m),
      (TauCeti.twistedFourierCoeff 0 f.val j.val / gaussian τ (9*m) j.val) * x j := by
  simp only [value, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.coord_apply, TauCeti.thetaSectionsBasis_repr_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem lower_analytic_neighborhood {τ : ℂ} (hτ : 0 < τ.im) (m : ℕ)
    (hLower : ∀ j < m, ∀ k : Fin (9*j), AnalyticAt ℂ (fun t ↦ walls t j k) τ) :
    ∃ O : Set ℂ, IsOpen O ∧ τ ∈ O ∧ (∀ t ∈ O, 0 < t.im) ∧
      ∀ t ∈ O, ∀ j k, AnalyticAt ℂ (fun u ↦ below (walls u) m j k) t := by
  have hl : ∀ᶠ t in 𝓝 τ, ∀ i : Σ (j : Fin m), Fin (9*j.val),
      AnalyticAt ℂ (fun u ↦ walls u i.1.val i.2) t :=
    Filter.eventually_all.mpr fun i ↦ (hLower i.1.val i.1.isLt i.2).eventually_analyticAt
  have hPositive := Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds hτ)
  obtain ⟨O, hOsub, hOopen, hOmem⟩ := mem_nhds_iff.mp (hPositive.and hl)
  refine ⟨O, hOopen, hOmem, fun t ht ↦ (hOsub ht).1, fun t ht j k ↦ ?_⟩
  by_cases hj : j < m
  · simpa only [below, ite_eq_left hj] using (hOsub ht).2 ⟨⟨j,hj⟩,k⟩
  · simp only [below, ite_eq_right hj, Pi.zero_apply]
    exact analyticAt_const

private theorem local_obstruction_systems
    (span : ∀ t : ℂ, 0 < t.im → BracketsSpan t)
    (solves : ∀ t : ℂ, ∀ ht : 0 < t.im, Solves t ht (walls t))
    (m : ℕ) (hm : 2 ≤ m) (τ : ℂ) (hτ : 0 < τ.im)
    (hLower : ∀ j < m, ∀ k : Fin (9*j), AnalyticAt ℂ (fun t ↦ walls t j k) τ) :
    ∃ (N : ℕ) (A : ℂ → Matrix (Fin N) (Fin (9*m)) ℂ) (r : ℂ → Fin N → ℂ),
      (∀ i j, AnalyticAt ℂ (fun t ↦ A t i j) τ) ∧ (∀ i, AnalyticAt ℂ (fun t ↦ r t i) τ) ∧
      Function.Injective (A τ).mulVec ∧ (∀ᶠ t in 𝓝 τ, A t *ᵥ walls t m = r t) := by
  classical
  obtain ⟨N, B, hB, hspan⟩ := finite_bracket_tests hτ m hm (span τ hτ)
  choose a b f g ha hb hmAB hBval using hB
  obtain ⟨O, hO, hτO, hUpper, hWalls⟩ := lower_analytic_neighborhood hτ m hLower
  let w (t : ℂ) := below (walls t) m
  let F (i : Fin N) := thetaArray hτ (ha i) (f i)
  let G (i : Fin N) := thetaArray hτ (hb i) (g i)
  have hFa (i : Fin N) (t : ℂ) (ht : t ∈ O) (z : ℂ) :
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ F i p.1 p.2) (t,z) :=
    thetaArray_analyticAt hτ (ha i) (f i) (hUpper t ht) z
  have hGa (i : Fin N) (t : ℂ) (ht : t ∈ O) (z : ℂ) :
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ G i p.1 p.2) (t,z) :=
    thetaArray_analyticAt hτ (hb i) (g i) (hUpper t ht) z
  have hFm (i : Fin N) (t : ℂ) : F i t ∈ Sections t (a i) := thetaArray_mem hτ (ha i) (f i) t
  have hGm (i : Fin N) (t : ℂ) : G i t ∈ Sections t (b i) := thetaArray_mem hτ (hb i) (g i) t
  have hFu (i : Fin N) := exists_analytic_polars O hO hUpper (w := w) hWalls (a i)
    (hFa i) (fun t _ ↦ hFm i t)
  have hGv (i : Fin N) := exists_analytic_polars O hO hUpper (w := w) hWalls (b i)
    (hGa i) (fun t _ ↦ hGm i t)
  choose U hU hUP using hFu
  choose V hV hVP using hGv
  let A (t : ℂ) (i : Fin N) (j : Fin (9*m)) : ℂ :=
    TauCeti.twistedFourierCoeff 0 (bracket (a i) (b i) (F i t) (G i t)) j.val / gaussian t (9*m) j.val
  let r (t : ℂ) (i : Fin N) := -obstruction t (w t) (a i) m (U i t) (V i t)
  refine ⟨N, fun t ↦ Matrix.of (A t), r, ?_, ?_, ?_, ?_⟩
  · intro i j
    change AnalyticAt ℂ (fun t ↦ A t i j) τ
    apply (twistedFourierCoeff_analyticAt (τ := τ) (j := j.val) fun z ↦
      bracket_analyticAt (a i) (b i) (hFa i τ hτO z) (hGa i τ hτO z)).div
      (by unfold gaussian Function.Periodic.qParam; fun_prop)
    exact Function.Periodic.qParam_ne_zero _
  · intro i
    exact (obstruction_analyticAt (hWalls τ hτO) (hU i τ hτO) (hV i τ hτO) (a i) m).neg
  · intro x y he
    have hbase (i : Fin N) : bracket (a i) (b i) (F i τ) (G i τ) = (B i).val := by
      simp only [F, G, thetaArray_base]
      exact (hBval i).symm
    have hAeval (v : Vec (9*m)) (i : Fin N) :
        ((Matrix.of (A τ)) *ᵥ v) i = value τ hτ m v (B i) := by
      rw [value_apply_fourier]
      change (∑ j, A τ i j * v j) = _
      simp only [A, hbase]
    apply value_injective τ hτ m
    have hz : value τ hτ m x - value τ hτ m y = 0 := by
      apply LinearMap.ext
      intro u
      have hu : u ∈ Submodule.span ℂ (Set.range B) := hspan ▸ Submodule.mem_top
      rw [LinearMap.zero_apply]
      refine Submodule.span_induction (fun v ⟨i, hi⟩ ↦ ?_) (by simp) ?_ ?_ hu
      · subst v
        rw [LinearMap.sub_apply, ← hAeval x i, ← hAeval y i, he, sub_self]
      · intro u v _ _ hu hv
        rw [map_add, hu, hv, add_zero]
      · intro c v _ hv
        simp [hv]
    exact sub_eq_zero.mp hz
  · filter_upwards [hO.mem_nhds hτO] with t ht
    funext i
    have hs := (solves t (hUpper t ht)).2 m hm
    obtain ⟨_, _, B', hB', he⟩ := hs (a i) (b i) (ha i) (hb i) (hmAB i)
      ⟨F i t, hFm i t⟩ ⟨G i t, hGm i t⟩
    have hEq := he (U i t) (V i t) (hUP i t ht) (hVP i t ht)
    rw [value_apply_fourier, hB'] at hEq
    exact hEq

/-- Holomorphic dependence of degree-nine wall coordinates follows from the
bracket-span theorem and pointwise construction by a plane cubic. -/
theorem holomorphic_of_brackets_span_plane_cubic
    (span : ∀ t : ℂ, 0 < t.im → BracketsSpan t)
    (cubic : ∀ t : ℂ, ∀ ht : 0 < t.im, PlaneCubic t ht) (m : ℕ) (k : Fin m) :
    DifferentiableOn ℂ (fun τ ↦ g τ m k) UpperHalfPlane.upperHalfPlaneSet :=
  holomorphic_of_local_systems
    (local_obstruction_systems span (fun t ht ↦
      (reconstruction_of_brackets_span_lifts_iff_plane_cubic (span t ht)
        (lifts_iff t ht) (cubic t ht)).1)) m k

theorem holomorphic_of_plane_cubic
    (cubic : ∀ t : ℂ, ∀ ht : 0 < t.im, PlaneCubic t ht) (m : ℕ) (k : Fin m) :
    AnalyticOnNhd ℂ (fun τ ↦ g τ m k) UpperHalfPlane.upperHalfPlaneSet :=
  (holomorphic_of_brackets_span_plane_cubic (fun t ht ↦ brackets_span t ht) cubic m k).analyticOnNhd
    UpperHalfPlane.isOpen_upperHalfPlaneSet

end DegreeNine
