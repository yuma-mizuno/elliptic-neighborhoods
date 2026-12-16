module

public import FormalNeighborhoods.DegreeNine.Completion.FullTransfer
public import FormalNeighborhoods.DegreeNine.Fourier.Defs
import FormalNeighborhoods.Analysis.QParam
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The two-variable modular laws of the reduced completion -/
@[expose] public section
noncomputable section

namespace DegreeNine

open Filter Set
open scoped ComplexConjugate Topology
local notation "e" => Function.Periodic.qParam 1

private theorem eqOn_of_real_interval {f g : ℂ → ℂ} {U : Set ℂ} {x : ℝ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U)
    (hx : (x : ℂ) ∈ U) (he : ∀ᶠ t : ℝ in 𝓝 x, f t = g t) : EqOn f g U := by
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hU hx
  have ht : Tendsto (fun u : ℝ ↦ (u : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  by_contra! h
  have hbad := ht.eventually h
  have hgood := he.filter_mono (nhdsWithin_le_nhds (s := ({x} : Set ℝ)ᶜ))
  obtain ⟨_, hf⟩ := ((hbad.and hgood).mono fun _ h ↦ h.1 h.2).exists
  exact hf

private def polarized (x y : ℂ) : ℂ × ℂ := (x+Complex.I*y, x-Complex.I*y)

private theorem polarized_mem (x y : ℂ) :
    polarized x y ∈ domain ↔ -y.re < x.im ∧ x.im < y.re := by
  change _ < _ ∧ _ < _ ↔ _
  simp only [polarized, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

private theorem analytic_polarized_left (x y : ℂ) :
    AnalyticAt ℂ (fun u ↦ polarized u y) x := by
  exact (analyticAt_id.add analyticAt_const).prod (analyticAt_id.sub analyticAt_const)

private theorem analytic_polarized_right (x y : ℂ) :
    AnalyticAt ℂ (polarized x) y := by
  have h : AnalyticAt ℂ (fun t : ℂ ↦ Complex.I*t) y := analyticAt_const.mul analyticAt_id
  exact (analyticAt_const.add h).prod (analyticAt_const.sub h)

/-- A holomorphic function on the two half-planes is determined on the conjugate diagonal. -/
theorem eqOn_of_conjugate_diagonal {f g : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f domain) (hg : AnalyticOnNhd ℂ g domain)
    (he : ∀ τ : ℂ, 0 < τ.im → f (τ,conj τ) = g (τ,conj τ)) : EqOn f g domain := by
  have hreal (x : ℝ) (y : ℂ) (hy : 0 < y.re) : f (polarized x y) = g (polarized x y) := by
    let V := {y : ℂ | 0 < y.re}
    have hv (t : ℂ) (ht : t ∈ V) : polarized (x : ℂ) t ∈ domain := by
      change 0 < t.re at ht
      exact (polarized_mem _ _).mpr ⟨by simpa using ht, by simpa using ht⟩
    have H := eqOn_of_real_interval (x := 1) (U := V) (f := fun t ↦ f (polarized x t))
      (g := fun t ↦ g (polarized x t))
      (fun z hz ↦ (hf _ (hv z hz)).comp (analytic_polarized_right _ z))
      (fun z hz ↦ (hg _ (hv z hz)).comp (analytic_polarized_right _ z))
      (convex_halfSpace_re_gt 0).isPreconnected (by simp [V])
    apply H _ hy
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    have him : 0 < ((x : ℂ) + Complex.I * (t : ℂ)).im := by simp [Complex.mul_im, ht]
    have h := he _ him
    simpa [polarized, map_mul, Complex.conj_I, sub_eq_add_neg] using h
  intro p hp
  let x := (p.1+p.2)/2
  let y := (p.1-p.2)/(2*Complex.I)
  have heq : polarized x y = p := by
    apply Prod.ext <;> dsimp only [polarized, x, y] <;> field_simp [Complex.I_ne_zero] <;> ring
  have hℓ := (polarized_mem x y).mp (heq ▸ hp)
  have hy : 0 < y.re := by linarith [hℓ.1,hℓ.2]
  let U := {x : ℂ | -y.re < x.im} ∩ {x : ℂ | x.im < y.re}
  have hv (t : ℂ) (ht : t ∈ U) : polarized t y ∈ domain := (polarized_mem _ _).mpr ht
  have H := eqOn_of_real_interval (x := 0) (U := U) (f := fun t ↦ f (polarized t y))
    (g := fun t ↦ g (polarized t y))
    (fun z hz ↦ (hf _ (hv z hz)).comp (f := fun t ↦ polarized t y) (analytic_polarized_left z y))
    (fun z hz ↦ (hg _ (hv z hz)).comp (f := fun t ↦ polarized t y) (analytic_polarized_left z y))
    ((convex_halfSpace_im_gt (-y.re)).inter (convex_halfSpace_im_lt y.re)).isPreconnected
    (by simp [U, hy])
    (Eventually.of_forall fun t : ℝ ↦ hreal t y hy)
  exact heq ▸ H hℓ

private theorem phase_triple {m : ℕ} (k : Fin m) :
    e (phase (9*m) (tripleIndex k).val : ℂ) = e (phase m k.val : ℂ) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  have he : (phase (9*m) (tripleIndex k).val : ℂ) = (phase m k.val : ℂ) + (-(k.val : ℤ) : ℤ) := by
    simp [phase, tripleIndex]
    field_simp
    ring
  rw [he]
  have h (z w : ℂ) : e (z+w) = e z * e w := by simp [Function.Periodic.qParam, Complex.exp_add, mul_add]
  have hp : e (((-(k.val : ℤ)) : ℤ) : ℂ) = 1 := by
    simpa [Function.Periodic.qParam, mul_comm] using Complex.exp_int_mul_two_pi_mul_I (-(k.val : ℤ))
  rw [h, hp, mul_one]

theorem diagonal_translate (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) :
    diagonal (τ+1) m = T (diagonal τ m) := by
  funext k
  have h := full_diagonal_translate τ hτ m k.pos (tripleIndex k)
  rw [full_diagonal_eq_inflate (τ+1), full_diagonal_eq_inflate τ, phase_triple] at h
  exact (inflateRow_tripleIndex _ _).symm.trans (h.trans (congrArg (e (phase m k.val : ℂ) * ·)
    (inflateRow_tripleIndex _ _)))

private theorem negative_inverse_im_neg {u : ℂ} (hu : u.im < 0) : (-1/u).im < 0 := by
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_neg_of_neg_of_pos hu (Complex.normSq_pos.mpr fun h ↦ hu.ne (by simp [h]))

private theorem analytic_J {τ : ℂ} (hτ : 0 < τ.im) : AnalyticAt ℂ J τ := by
  have hs : -Complex.I*τ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa [Complex.mul_re] using hτ))
  have ha : AnalyticAt ℂ (fun z ↦ Complex.log (-Complex.I*z)) τ :=
    (analyticAt_clog hs).comp (f := fun z ↦ -Complex.I*z) (analyticAt_const.mul analyticAt_id)
  refine (ha.div_const (c := 2)).cexp.congr ?_
  have h := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hτ
  filter_upwards [h] with t ht
  rw [J, sqrt_eq_exp (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (fun z ↦ (show 0 < t.im from ht).ne' (by simp [z])))]
  rfl

/-- Translation of the two arguments acts on the reduced completion by the translation matrix. -/
theorem completed_translate (τ u : ℂ) (hτ : 0 < τ.im) (hu : u.im < 0) (m : ℕ) :
    completed (τ+1) (u+1) m = T (completed τ u m) := by
  funext k
  let f : ℂ × ℂ → ℂ := fun p ↦ completed (p.1+1) (p.2+1) m k
  let g : ℂ × ℂ → ℂ := fun p ↦ T (completed p.1 p.2 m) k
  apply eqOn_of_conjugate_diagonal (f := f) (g := g) _ _ _ (show (τ,u) ∈ domain from ⟨hτ,hu⟩)
  · intro p hp
    have hmem : (p.1+1,p.2+1) ∈ domain := ⟨by simpa using hp.1, by simpa using hp.2⟩
    exact (completed_spec.analytic m k _ hmem).comp (f := fun q : ℂ × ℂ ↦ (q.1+1,q.2+1))
      ((analyticAt_fst.add analyticAt_const).prod (analyticAt_snd.add analyticAt_const))
  · intro p hp
    exact analyticAt_const.mul (completed_spec.analytic m k p hp)
  · intro t ht
    simpa [f, g, diagonal] using congrFun (diagonal_translate t ht m) k

/-- The holomorphic row inherits the translation matrix by taking the lower-half-plane limit. -/
theorem g_translate (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) : g (τ+1) m = T (g τ m) := by
  funext k
  have := FormalNeighborhoods.im_atBot_neBot
  have hShift : Tendsto (fun u : ℂ ↦ u + 1) (comap Complex.im atBot) (comap Complex.im atBot) := by
    apply tendsto_comap_iff.mpr
    simpa [Function.comp_def] using (tendsto_comap : Tendsto Complex.im (comap Complex.im atBot) atBot)
  have hL := (completed_spec.pointwise_limit (translate_im_pos hτ) m k).comp hShift
  have hR := (completed_spec.pointwise_limit hτ m k).const_mul (e (phase m k.val : ℂ))
  have he : (fun u ↦ completed (τ+1) (u+1) m k) =ᶠ[comap Complex.im atBot]
      fun u ↦ e (phase m k.val : ℂ) * completed τ u m k := by
    filter_upwards [tendsto_comap.eventually (eventually_lt_atBot (0 : ℝ))] with u hu
    exact congrFun (completed_translate τ u hτ hu m) k
  exact tendsto_nhds_unique (hL.congr' he) hR

/-- Removing the diagonal phase gives period one in the lattice parameter. -/
theorem periodic_untwist (m : ℕ) (k : Fin m) :
    Function.Periodic (untwist k ∘ UpperHalfPlane.ofComplex) 1 := by
  apply UpperHalfPlane.periodic_comp_ofComplex (h := 1)
  intro τ
  simp only [untwist, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm 1 (τ : ℂ)]
  rw [g_translate τ τ.im_pos m]
  simp only [T, mul_add, mul_one, Function.Periodic.qParam_one_add, mul_assoc]
  have he : e (-(phase m k.val : ℂ)) * e (phase m k.val : ℂ) = 1 := by
    rw [← Function.Periodic.qParam_one_add, neg_add_cancel]
    simp [Function.Periodic.qParam]
  rw [← mul_assoc (e (-(phase m k.val : ℂ))), he, one_mul]

/-- Simultaneous inversion of the two arguments acts on the reduced completion by the inversion
matrix and its weight factor. -/
theorem completed_invert (τ u : ℂ) (hτ : 0 < τ.im) (hu : u.im < 0) (m : ℕ) (hm : 0 < m) :
    completed (-1/τ) (-1/u) m = J τ^(3*(m-1)) • S (completed τ u m) := by
  funext k
  let f : ℂ × ℂ → ℂ := fun p ↦ completed (-1/p.1) (-1/p.2) m k
  let g : ℂ × ℂ → ℂ := fun p ↦ (J p.1^(3*(m-1)) • S (completed p.1 p.2 m)) k
  apply eqOn_of_conjugate_diagonal (f := f) (g := g) _ _ _ (show (τ,u) ∈ domain from ⟨hτ,hu⟩)
  · intro p hp
    have hmem : (-1/p.1,-1/p.2) ∈ domain :=
      ⟨TauCeti.im_neg_one_div_pos hp.1, negative_inverse_im_neg hp.2⟩
    have h1 : p.1 ≠ 0 := fun h ↦ (show 0 < p.1.im from hp.1).ne' (by simp [h])
    have h2 : p.2 ≠ 0 := fun h ↦ (show p.2.im < 0 from hp.2).ne (by simp [h])
    exact (completed_spec.analytic m k _ hmem).comp
      (f := fun q : ℂ × ℂ ↦ (-1/q.1,-1/q.2))
      ((analyticAt_const.div analyticAt_fst h1).prod (analyticAt_const.div analyticAt_snd h2))
  · intro p hp
    have hJ : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ J q.1 ^ (3*(m-1))) p :=
      (((analytic_J hp.1).comp (f := Prod.fst) analyticAt_fst).pow _)
    have hS : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ S (completed q.1 q.2 m) k) p := by
      simp only [S_apply_exponential]
      have hsum := Finset.analyticAt_sum Finset.univ
        (f := fun j (q : ℂ × ℂ) ↦ e (-(k.val : ℂ)*j.val/m) * completed q.1 q.2 m j)
        (fun j _ ↦ analyticAt_const.mul (completed_spec.analytic m j p hp))
      exact analyticAt_const.mul (hsum.congr (Eventually.of_forall fun _ ↦ Finset.sum_apply _ _ _))
    exact hJ.mul hS
  · intro t ht
    simpa [f, g, diagonal] using congrFun (diagonal_invert t ht m hm) k

end DegreeNine
