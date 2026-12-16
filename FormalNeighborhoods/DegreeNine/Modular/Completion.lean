module

public import FormalNeighborhoods.DegreeNine.Completion.FullTransfer
public import FormalNeighborhoods.DegreeNine.Fourier.Defs
import FormalNeighborhoods.Analysis.ConjugateDiagonal
import FormalNeighborhoods.Analysis.QParam
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The two-variable modular laws of the reduced completion -/
@[expose] public section
noncomputable section

namespace DegreeNine

open Filter
open scoped ComplexConjugate Topology
local notation "e" => Function.Periodic.qParam 1

private theorem phase_triple {m : ℕ} (k : Fin m) :
    e (phase (9*m) (tripleIndex k).val : ℂ) = e (phase m k.val : ℂ) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  have he : (phase (9*m) (tripleIndex k).val : ℂ) = (phase m k.val : ℂ) + (-(k.val : ℤ) : ℤ) := by
    simp [phase, tripleIndex]
    field_simp
    ring
  rw [he, Function.Periodic.qParam_one_add, Function.Periodic.qParam_one_intCast, mul_one]

theorem diagonal_translate (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) :
    diagonal (τ+1) m = T (diagonal τ m) := by
  funext k
  have h := full_diagonal_translate τ hτ m k.pos (tripleIndex k)
  rw [full_diagonal_eq_inflate (τ+1), full_diagonal_eq_inflate τ, phase_triple] at h
  exact (inflateRow_tripleIndex _ _).symm.trans (h.trans (congrArg (e (phase m k.val : ℂ) * ·)
    (inflateRow_tripleIndex _ _)))

private theorem analytic_J {τ : ℂ} (hτ : 0 < τ.im) : AnalyticAt ℂ J τ := by
  have hs : -Complex.I*τ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa [Complex.mul_re] using hτ))
  exact (analyticAt_const.mul analyticAt_id).cpow analyticAt_const hs

/-- Translation of the two arguments acts on the reduced completion by the translation matrix. -/
theorem completed_translate (τ u : ℂ) (hτ : 0 < τ.im) (hu : u.im < 0) (m : ℕ) :
    completed (τ+1) (u+1) m = T (completed τ u m) := by
  funext k
  let f : ℂ × ℂ → ℂ := fun p ↦ completed (p.1+1) (p.2+1) m k
  let g : ℂ × ℂ → ℂ := fun p ↦ T (completed p.1 p.2 m) k
  apply FormalNeighborhoods.eqOn_of_conjugate_diagonal (f := f) (g := g) _ _ _ (show (τ,u) ∈ domain from ⟨hτ,hu⟩)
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
  apply FormalNeighborhoods.eqOn_of_conjugate_diagonal (f := f) (g := g) _ _ _ (show (τ,u) ∈ domain from ⟨hτ,hu⟩)
  · intro p hp
    have hmem : (-1/p.1,-1/p.2) ∈ domain := by
      refine ⟨TauCeti.im_neg_one_div_pos hp.1, ?_⟩
      have hu' : 0 < (-p.2).im := by simpa using hp.2
      change (-1/p.2).im < 0
      rw [neg_div, Complex.neg_im, neg_lt_zero]
      simpa using TauCeti.im_neg_one_div_pos hu'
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
