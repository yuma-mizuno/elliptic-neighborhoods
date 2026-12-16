module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Complex.MittagLeffler
public import TauCeti.Analysis.Complex.Periodic.Basic
import Mathlib.Analysis.Normed.Module.Connected
import FormalNeighborhoods.Formal.Family.Calculus

/-!
# Bézout identities for periodic entire functions

A finite family of holomorphic functions without common zeros generates the unit ideal on the
domains considered here. For entire period-one functions the Bézout coefficients can also be
taken entire and period one.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open Filter Set
open scoped Topology

private theorem analytic_normalForm {U : Set ℂ} {f : ℂ → ℂ} (hf : MeromorphicOn f U)
    (h : ∀ z ∈ U, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ f =ᶠ[𝓝[≠] z] g) :
    AnalyticOnNhd ℂ (toMeromorphicNFOn f U) U := by
  intro z hz
  obtain ⟨g,hg,he⟩ := h z hz
  apply ((meromorphicNFOn_toMeromorphicNFOn f U) hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
  rw [meromorphicOrderAt_toMeromorphicNFOn hf hz, meromorphicOrderAt_congr he]
  exact hg.meromorphicOrderAt_nonneg

private theorem normalForm_eq_at {U : Set ℂ} {f : ℂ → ℂ} (hf : MeromorphicOn f U)
    {z : ℂ} (hz : z ∈ U) (h : AnalyticAt ℂ f z) : toMeromorphicNFOn f U z = f z := by
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf hz, toMeromorphicNFAt_eq_self.mpr h.meromorphicNFAt]

/-- A finite family of holomorphic functions without a common zero on a plane domain generates
the unit ideal in the ring of holomorphic functions on that domain. -/
theorem analytic_bezout {ι : Type*} [Fintype ι] {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsConnected U) {f : ι → ℂ → ℂ} (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hnz : ∀ z ∈ U, ∃ i, f i z ≠ 0) :
    ∃ g : ι → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (g i) U) ∧ ∀ z ∈ U, ∑ i, f i z * g i z = 1 := by
  classical
  obtain ⟨z₀,hz₀⟩ := hUc.nonempty
  obtain ⟨i₀,hi₀⟩ := hnz z₀ hz₀
  let E := U ∩ (f i₀) ⁻¹' ({0} : Set ℂ)
  have hEU : E ⊆ U := inter_subset_left
  have he : Eᶜ ∈ codiscreteWithin U := by
    refine Filter.mem_of_superset ((hf i₀).preimage_zero_mem_codiscreteWithin hi₀ hz₀ hUc) ?_
    intro z hz hE
    exact hz hE.2
  have hloc₀ (z : ℂ) (hz : z ∈ U) : ∀ᶠ w in 𝓝[≠] z, f i₀ w ≠ 0 := by
    have h := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp
      ((hf i₀).preimage_zero_mem_codiscreteWithin hi₀ hz₀ hUc)) z hz
    have hU' : U ∈ 𝓝[≠] z := nhdsWithin_le_nhds (hU.mem_nhds hz)
    filter_upwards [h,hU'] with w hw hwU
    exact hw.resolve_right (by simpa using hwU)
  choose i hI using fun z : E ↦ hnz z.val z.property.1
  let P (j : ι) (a : E) (w : ℂ) := if j = i a then (f i₀ w * f j w)⁻¹ else 0
  have hmP (j : ι) (a : E) : MeromorphicAt (P j a) a.val := by
    by_cases hj : j = i a
    · simp only [P,ite_eq_left hj]
      exact (((hf i₀ a.val a.property.1).mul (hf j a.val a.property.1)).meromorphicAt).inv
    · simpa only [P,ite_eq_right hj] using (MeromorphicAt.const (0 : ℂ) a.val)
  have hml (j : ι) := TauCeti.exists_meromorphic_prescribed_principal_parts (F := ℂ)
    hEU he (P j) (hmP j)
  choose h hM hParts hDiff using hml
  let B (j : ι) (w : ℂ) := f i₀ w * h j w
  let C (w : ℂ) := (f i₀ w)⁻¹ - ∑ j, f j w * h j w
  have hMb (j : ι) : MeromorphicOn (B j) U :=
    fun z hz ↦ ((hf i₀ z hz).meromorphicAt).mul (hM j z hz)
  have hMc : MeromorphicOn C U := by
    intro z hz
    exact ((hf i₀ z hz).meromorphicAt.inv).sub
      (MeromorphicAt.fun_sum fun j _ ↦ ((hf j z hz).meromorphicAt).mul (hM j z hz))
  have hdOff (j : ι) (z : ℂ) (hz : z ∈ U) (hn : f i₀ z ≠ 0) : AnalyticAt ℂ (h j) z := by
    have hu : IsOpen (U \ E) := by
      have hset : U \ E = U ∩ (f i₀ ⁻¹' ({0} : Set ℂ))ᶜ := by grind
      rw [hset]
      exact (hf i₀).continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
    have ht : z ∈ U \ E := ⟨hz, fun hh ↦ hn hh.2⟩
    exact (hDiff j).analyticOnNhd hu z ht
  have hB (j : ι) (z : ℂ) (hz : z ∈ U) :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ B j =ᶠ[𝓝[≠] z] g := by
    by_cases hn : f i₀ z = 0
    · let a : E := ⟨z,hz,hn⟩
      obtain ⟨b,hb,hb'⟩ := hParts j a
      by_cases hj : j = i a
      · have hbz : f j z ≠ 0 := hj ▸ hI a
        refine ⟨fun w ↦ f i₀ w * b w + (f j w)⁻¹,
          ((hf i₀ z hz).mul hb).add ((hf j z hz).inv hbz), ?_⟩
        filter_upwards [hb', hloc₀ z hz,
          ((hf j z hz).continuousAt.eventually_ne hbz).filter_mono nhdsWithin_le_nhds] with w hw hw₀ hwj
        change h j w - P j a w = b w at hw
        simp only [P,ite_eq_left hj] at hw
        change f i₀ w * h j w = _
        rw [← hw,mul_sub,mul_inv,← mul_assoc,mul_inv_cancel₀ hw₀,one_mul,sub_add_cancel]
      · refine ⟨fun w ↦ f i₀ w * b w, (hf i₀ z hz).mul hb, ?_⟩
        filter_upwards [hb'] with w hw
        change h j w - P j a w = b w at hw
        simpa [B,P,hj] using congrArg (f i₀ w * ·) hw
    · exact ⟨B j, (hf i₀ z hz).mul (hdOff j z hz hn),EventuallyEq.rfl⟩
  have hC (z : ℂ) (hz : z ∈ U) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ C =ᶠ[𝓝[≠] z] g := by
    by_cases h0 : f i₀ z = 0
    · let a : E := ⟨z,hz,h0⟩
      choose b hb hb' using fun j : ι ↦ hParts j a
      refine ⟨fun w ↦ -∑ j, f j w * b j w,
        (analyticAt_finset_sum_apply Finset.univ (fun j _ ↦ (hf j z hz).mul (hb j))).neg, ?_⟩
      have hall : ∀ᶠ w in 𝓝[≠] z, ∀ j, h j w - P j a w = b j w := eventually_all.2 hb'
      filter_upwards [hall,hloc₀ z hz,
        ((hf (i a) z hz).continuousAt.eventually_ne (hI a)).filter_mono nhdsWithin_le_nhds] with w hw hw₀ hwi
      have hb₀ : (∑ j, f j w * P j a w) = (f i₀ w)⁻¹ := by
        rw [Finset.sum_eq_single (i a)]
        · simp only [P,ite_eq_left rfl,mul_inv]
          rw [mul_left_comm,mul_inv_cancel₀ hwi,mul_one]
        · intro j _ hj
          simp [P,hj]
        · simp
      simp only [C, ← hw, mul_sub, Finset.sum_sub_distrib, hb₀]
      ring
    · refine ⟨C, ((hf i₀ z hz).inv h0).sub ?_, EventuallyEq.rfl⟩
      exact analyticAt_finset_sum_apply Finset.univ (fun j _ ↦ (hf j z hz).mul (hdOff j z hz h0))
  let B' (j : ι) := toMeromorphicNFOn (B j) U
  let C' := toMeromorphicNFOn C U
  have eB (j : ι) : AnalyticOnNhd ℂ (B' j) U := analytic_normalForm (hMb j) (hB j)
  have eC : AnalyticOnNhd ℂ C' U := analytic_normalForm hMc hC
  let G (j : ι) := if j = i₀ then B' j + C' else B' j
  have eG (j : ι) : AnalyticOnNhd ℂ (G j) U := by
    by_cases hj : j = i₀
    · subst j
      simpa only [G,ite_true] using (eB i₀).add eC
    · simpa only [G,ite_eq_right hj] using eB j
  refine ⟨G,eG,?_⟩
  have eSum : AnalyticOnNhd ℂ (fun z ↦ ∑ j, f j z * G j z) U :=
    fun z hz ↦ analyticAt_finset_sum_apply Finset.univ (fun j _ ↦ (hf j z hz).mul (eG j z hz))
  refine eSum.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc.isPreconnected hz₀ ?_
  filter_upwards [hU.mem_nhds hz₀, (hf i₀ z₀ hz₀).continuousAt.eventually_ne hi₀] with z hz hn
  have h1 (j : ι) : B' j z = B j z :=
    normalForm_eq_at (hMb j) hz ((hf i₀ z hz).mul (hdOff j z hz hn))
  have h2 : C' z = C z := normalForm_eq_at hMc hz
    (((hf i₀ z hz).inv hn).sub
      (analyticAt_finset_sum_apply Finset.univ (fun j _ ↦ (hf j z hz).mul (hdOff j z hz hn))))
  have h3 (j : ι) : G j z = B j z + (if j = i₀ then C z else 0) := by
    by_cases hj : j = i₀ <;> simp [G,hj,h1,h2]
  simp only [h3,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,B,C]
  have hb : ∑ j, f j z * (f i₀ z * h j z) = f i₀ z * ∑ j, f j z * h j z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hb,mul_sub,mul_inv_cancel₀ hn]
  ring

/-- Bézout's identity for entire functions on the cylinder. -/
theorem periodic_bezout {ι : Type*} [Fintype ι] {f : ι → ℂ → ℂ}
    (hf : ∀ i, Differentiable ℂ (f i)) (hp : ∀ i, Function.Periodic (f i) (1 : ℂ))
    (hnz : ∀ z, ∃ i, f i z ≠ 0) :
    ∃ g : ι → ℂ → ℂ, (∀ i, Differentiable ℂ (g i) ∧ Function.Periodic (g i) (1 : ℂ)) ∧
      ∀ z : ℂ, ∑ i, f i z * g i z = 1 := by
  open Function.Periodic in
  let F (i : ι) := cuspFunction 1 (f i)
  let U := ({0} : Set ℂ)ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hU' : IsConnected U := isConnected_compl_singleton_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]; norm_num) 0
  have he (i : ι) (z : ℂ) : F i (Function.Periodic.qParam 1 z) = f i z :=
    Function.Periodic.eq_cuspFunction one_ne_zero (hp i) z
  have hF (i : ι) : AnalyticOnNhd ℂ (F i) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro q hq
    have hq' : q ≠ 0 := hq
    rw [← Function.Periodic.qParam_right_inv (show (1 : ℝ) ≠ 0 by norm_num) hq']
    exact (Function.Periodic.differentiableAt_cuspFunction one_ne_zero (hp i) (hf i _)).differentiableWithinAt
  have hnF (q : ℂ) (hq : q ∈ U) : ∃ i, F i q ≠ 0 := by
    have hq' : q ≠ 0 := hq
    rw [← Function.Periodic.qParam_right_inv (show (1 : ℝ) ≠ 0 by norm_num) hq']
    simpa only [he] using hnz (Function.Periodic.invQParam 1 q)
  obtain ⟨G,hG,eG⟩ := analytic_bezout hU hU' hF hnF
  let g (i : ι) (z : ℂ) := G i (Function.Periodic.qParam 1 z)
  have hq (z : ℂ) : Function.Periodic.qParam 1 z ∈ U := Complex.exp_ne_zero _
  refine ⟨g, fun i ↦ ⟨?_, (show Function.Periodic (Function.Periodic.qParam 1) (1 : ℂ) from
    by simpa using TauCeti.Periodic.periodic_qParam 1).comp (G i)⟩, fun z ↦ ?_⟩
  · intro z
    have ha : AnalyticAt ℂ (Function.Periodic.qParam 1) z := by unfold Function.Periodic.qParam; fun_prop
    exact ((hG i _ (hq z)).comp ha).differentiableAt
  · simpa only [he,g] using eG _ (hq z)

end FormalNeighborhoods
