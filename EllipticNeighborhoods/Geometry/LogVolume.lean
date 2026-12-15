module

public import EllipticNeighborhoods.Geometry.Neighborhood
public import EllipticNeighborhoods.Analysis.Torus
import TauCeti.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The boundary residue and normalization of the logarithmic volume. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter TopologicalSpace
open scoped Topology Manifold ContDiff

variable {d : Data} {S : Surface d}

theorem jac_analytic {F : Plane → Plane} {p : Plane} (h : AnalyticAt ℂ F p) :
    AnalyticAt ℂ (jac F) p := by
  have h₁ := h.fderiv.clm_apply (analyticAt_const (v := ((1, 0) : Plane)))
  have h₂ := h.fderiv.clm_apply (analyticAt_const (v := ((0, 1) : Plane)))
  exact ((analyticAt_fst.comp h₁).mul (analyticAt_snd.comp h₂)).sub
    ((analyticAt_snd.comp h₁).mul (analyticAt_fst.comp h₂))

theorem change_jac_ne_zero (i j : Patch S) {y : S.M}
    (hi : y ∈ i.e.source) (hj : y ∈ j.e.source) : jac (change i j) (i.e y) ≠ 0 := by
  have he : change i i =ᶠ[𝓝 (i.e y)] id := i.e.eventually_right_inverse (i.e.map_source hi)
  have e : jac (change i i) (i.e y) = 1 := by
    unfold jac
    rw [he.fderiv_eq, fderiv_id]
    simp
  rw [change_jac_comp i j i hi hj hi] at e
  exact left_ne_zero_of_mul_eq_one e

theorem change_deriv_axis (i j : Patch S) (l : ℤ × ℤ)
    (z : ℂ) (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) :
    fderiv ℂ (change i j) (z, 0) (1, 0) = (1, 0) := by
  have h₁ := ((change_analytic i j l z hi hj).differentiableAt.hasFDerivAt).comp_hasDerivAt
    (f := fun w ↦ (w, (0 : ℂ))) z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z (0 : ℂ)))
  have h₂ : HasDerivAt (d.shift l) 1 z :=
    ((hasDerivAt_id' z).add_const (l.1 : ℂ)).add_const (l.2 * d.τ)
  apply h₁.unique
  apply (h₂.prodMk (hasDerivAt_const z (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [i.U.isOpen.eventually_mem hi, h₂.continuousAt.eventually
    (j.U.isOpen.eventually_mem hj)] with w hw hw'
  exact change_axis i j l w hw hw'

theorem Glues.residue_eq {ρ : Volume S} (h : Glues S ρ) (i j : Patch S) (l : ℤ × ℤ)
    (z : ℂ) (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) :
    residue (ρ j).val _ hj = residue (ρ i).val _ hi := by
  have hf := change_analytic i j l z hi hj
  have he := change_axis i j l z hi hj
  have hjac : jac (change i j) (z, 0) =
      (fderiv ℂ (change i j) (z, 0) (0, 1)).2 := by
    unfold jac
    rw [change_deriv_axis i j l z hi hj]
    simp
  have hn : jac (change i j) (z, 0) ≠ 0 := by
    have hs := j.src _ hj
    rw [d.proj_shift] at hs
    simpa only [i.axis z hi] using change_jac_ne_zero i j (i.src z hi) hs
  have hv := (hasDerivAt_const (0 : ℂ) z).prodMk (hasDerivAt_id' (0 : ℂ))
  have hd := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hv
  have hg := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hρi := (analyticOnNhd_rep (ρ i).val (z, 0) ⟨hi, rfl⟩).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt 0 hv
  have ha : AnalyticAt ℂ (rep (ρ j).val) (change i j (z, 0)) := by
    rw [he]; exact analyticOnNhd_rep _ _ ⟨hj, rfl⟩
  have hρj := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd
  have hJ := (jac_analytic hf).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hv
  have hd₁ := ((hasDerivAt_id' (0 : ℂ)).mul hρj).mul hJ
  have hd₂ := hg.mul hρi
  have e := hd₁.unique (hd₂.congr_of_eventuallyEq (hv.continuousAt.eventually (h i j l z hi hj)))
  have snd (x : Plane) : ContinuousLinearMap.snd ℂ ℂ ℂ x = x.2 := rfl
  simp only [Function.comp_apply, Pi.mul_apply, snd, he, zero_mul,
    one_mul, add_zero, rep_eq_residue _ hi, rep_eq_residue _ hj, ← hjac] at e
  exact mul_right_cancel₀ hn (e.trans (mul_comm _ _))

/-- The residue is a nowhere vanishing holomorphic function on the compact torus.
Read it on the universal cover to apply the degree-zero vanishing lemma. -/
theorem residue_constant {ρ : Volume S} (h : Glues S ρ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (i : Patch S) z (hz : z ∈ i.U), residue (ρ i).val z hz = c := by
  choose i hi using patch_cover S
  let f := fun z ↦ residue (ρ (i z)).val z (hi z)
  have he (j : Patch S) (z : ℂ) (hz : z ∈ j.U) : f z = residue (ρ j).val z hz := by
    simpa [Data.shift, f] using
      h.residue_eq j (i z) (0, 0) z hz (by simpa [Data.shift] using hi z)
  have hf : Differentiable ℂ f := by
    intro z
    have hg := analyticOnNhd_rep (ρ (i z)).val (z, 0) ⟨hi z, rfl⟩
    have ha := hg.differentiableAt.comp z
      (show DifferentiableAt ℂ (fun w : ℂ ↦ (w, (0 : ℂ))) z by fun_prop)
    apply ha.congr_of_eventuallyEq
    filter_upwards [(i z).U.isOpen.eventually_mem (hi z)] with w hw
    exact (he _ _ hw).trans (rep_eq_residue _ hw).symm
  have hd : CoefficientLaw d 0 f := by
    intro l z
    rw [pow_zero, one_mul]
    exact h.residue_eq (i z) (i (d.shift l z)) l z (hi z) (hi _)
  have hr := hf.restrictScalars ℝ
  have hc := normalD_global_const hr hd (funext fun z ↦
    (normalD_eq_zero_iff d.hτ (hr z)).mpr (hf z))
  exact ⟨f 0, residue_ne_zero _ (hi _), fun j z hz ↦ (he j z hz).symm.trans (hc z)⟩

theorem rep_spec {U : Opens ℂ} (f : O U) :
    TauCeti.holomorphicGerms.ofFun (rep f) (analyticOnNhd_rep f) = f :=
  (TauCeti.holomorphicGerms.exists_ofFun_eq f).choose_spec.choose_spec

def scaleVolume (ρ : Volume S) (c : ℂˣ) : Volume S :=
  fun i ↦ Units.map (algebraMap ℂ (O i.U)).toMonoidHom c * ρ i

theorem rep_scaleVolume (ρ : Volume S) (c : ℂˣ) (i : Patch S) {z : ℂ} (hz : z ∈ i.U) :
    rep (scaleVolume ρ c i).val =ᶠ[𝓝 (z, (0 : ℂ))] fun p ↦ (c : ℂ) * rep (ρ i).val p := by
  have he : rep (scaleVolume ρ c i).val =ᶠ[𝓝ˢ (axis i.U)] (c : ℂ) • rep (ρ i).val := by
    apply (TauCeti.holomorphicGerms.ofFun_eq_iff (analyticOnNhd_rep (scaleVolume ρ c i).val)
      (g := (c : ℂ) • rep (ρ i).val) ((analyticOnNhd_const (v := (c : ℂ))).smul (analyticOnNhd_rep (ρ i).val))).mp
    rw [rep_spec, TauCeti.holomorphicGerms.ofFun_smul _ _ (analyticOnNhd_rep (ρ i).val), rep_spec, Algebra.smul_def]
    rfl
  exact he.filter_mono (nhds_le_nhdsSet (show (z, (0 : ℂ)) ∈ axis i.U from ⟨hz, rfl⟩))

theorem Glues.scale {ρ : Volume S} (h : Glues S ρ) (c : ℂˣ) : Glues S (scaleVolume ρ c) := by
  intro i j l z hi hj
  have hf := (change_analytic i j l z hi hj).continuousAt.tendsto
  rw [change_axis i j l z hi hj] at hf
  filter_upwards [h i j l z hi hj, rep_scaleVolume ρ c i hi,
    hf.eventually (rep_scaleVolume ρ c j hj)] with p he h₁ h₂
  rw [h₁, h₂]
  linear_combination (c : ℂ) * he

theorem normalizedOmega_exists (g : BoundaryGerm d) : ∃ Ω, Normalized g Ω := by
  obtain ⟨ρ, h⟩ := g.trivial
  obtain ⟨c, hc, hres⟩ := residue_constant h
  let b := (Units.mk0 c hc)⁻¹
  refine ⟨_, h.scale b, fun i z hz ↦ ?_⟩
  rw [← rep_eq_residue _ hz, (rep_scaleVolume ρ b i hz).eq_of_nhds,
    rep_eq_residue _ hz, hres i z hz]
  exact inv_mul_cancel₀ hc

end EllipticNeighborhoods
