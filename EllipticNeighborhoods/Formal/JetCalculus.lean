module

public import EllipticNeighborhoods.Geometry.ChartPullback
public import EllipticNeighborhoods.Geometry.VolumeUniqueness
public import EllipticNeighborhoods.Formal.LogForm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology ContDiff


namespace Series

variable {f g : Plane → ℂ} {z : ℂ} {p : Plane}

def partialAt (v : Plane) (f : Plane → ℂ) (p : Plane) := fderiv ℂ f p v

theorem analytic_partialAt (v : Plane) (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (partialAt v f) p := hf.fderiv.clm_apply analyticAt_const

theorem partial_commute (v w : Plane) (hf : AnalyticAt ℂ f p) :
    partialAt v (partialAt w f) p = partialAt w (partialAt v f) p := by
  unfold partialAt
  simp only [fderiv_clm_apply hf.fderiv.differentiableAt (differentiableAt_const _),
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hf.contDiffAt.isSymmSndFDerivAt_of_omega v w

theorem jet_congr (h : f =ᶠ[𝓝 (z,0)] g) : sameAt z (jet f) (jet g) := by
  have he : (fun t ↦ f (z,t)) =ᶠ[𝓝 0] fun t ↦ g (z,t) :=
    h.comp_tendsto (show Continuous (fun t : ℂ ↦ (z,t)) by fun_prop).continuousAt
  intro k
  simp only [jet, coeff_mk, he.iteratedDeriv_eq]

theorem coeff_jet_zero (f : Plane → ℂ) (z : ℂ) : coeff 0 (jet f) z = f (z,0) := by
  simp [jet]

theorem jet_vertical (hf : AnalyticAt ℂ f (z, 0)) :
    sameAt z (derivative (jet f)) (jet (partialAt (0,1) f)) := by
  have he : deriv (fun t ↦ f (z,t)) =ᶠ[𝓝 0] fun t ↦ partialAt (0,1) f (z,t) := by
    have hc : Continuous (fun t : ℂ ↦ (z,t)) := by fun_prop
    filter_upwards [hc.continuousAt.eventually hf.eventually_analyticAt] with t ht
    exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t z) (hasDerivAt_id t))).deriv
  intro k
  simp only [coeff_derivative, Pi.mul_apply, Pi.add_apply, Pi.natCast_apply, Pi.one_apply,
    jet, coeff_mk, iteratedDeriv_succ', he.iteratedDeriv_eq, Nat.factorial_succ]
  push_cast
  field_simp

theorem jet_next (hf : AnalyticAt ℂ f (z, 0)) (k : ℕ) :
    coeff (k+1) (jet f) =ᶠ[𝓝 z] fun w ↦ coeff k (jet (partialAt (0,1) f)) w / (k+1 : ℂ) := by
  have hc : Continuous (fun w : ℂ ↦ (w, (0 : ℂ))) := by fun_prop
  filter_upwards [hc.continuousAt.eventually hf.eventually_analyticAt] with w hw
  rw [← jet_vertical hw k, coeff_derivative, Pi.mul_apply, Pi.add_apply,
    Pi.natCast_apply, Pi.one_apply, mul_div_cancel_right₀ _ (Nat.cast_add_one_ne_zero k)]

theorem jet_analytic (hf : AnalyticAt ℂ f (z, 0)) : jet f ∈ coeffsAnalytic z := by
  intro k
  induction k generalizing f with
  | zero =>
    rw [show coeff 0 (jet f) = fun w ↦ f (w,0) by ext w; exact coeff_jet_zero f w]
    exact hf.curry_left
  | succ k ih =>
    refine AnalyticAt.congr ?_ (jet_next hf k).symm
    exact (ih (analytic_partialAt _ hf)).div analyticAt_const (Nat.cast_add_one_ne_zero k)

theorem jet_horizontal (hf : AnalyticAt ℂ f (z, 0)) :
    sameAt z (dz (jet f)) (jet (partialAt (1,0) f)) := by
  intro k
  rw [coeff_dz]
  induction k generalizing f with
  | zero =>
    rw [coeff_jet_zero, show coeff 0 (jet f) = fun w ↦ f (w,0) by ext w; exact coeff_jet_zero f w]
    exact (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt z
      (HasDerivAt.prodMk (hasDerivAt_id z) (hasDerivAt_const z (0 : ℂ)))).deriv
  | succ k ih =>
    rw [(jet_next hf k).deriv_eq, deriv_div_const, ih (analytic_partialAt _ hf),
      (jet_next (analytic_partialAt (1,0) hf) k).eq_of_nhds]
    exact congrArg (· / (k+1 : ℂ)) (jet_congr
      (hf.eventually_analyticAt.mono fun _ ha ↦ partial_commute _ _ ha) k)


theorem jet_mul (hf : AnalyticAt ℂ f (z,0)) (hg : AnalyticAt ℂ g (z,0)) :
    evaluate z (jet (f * g)) = evaluate z (jet f) * evaluate z (jet g) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_evaluate, coeff_mul]
  simp only [coeff_evaluate, jet, coeff_mk]
  change iteratedDeriv n ((fun t ↦ f (z,t)) * (fun t ↦ g (z,t))) 0 / _ = _
  rw [iteratedDeriv_mul hf.curry_right.contDiffAt hg.curry_right.contDiffAt, Finset.sum_div,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have he : (n.choose k : ℂ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  rw [← he]
  have hne : (n.choose k : ℂ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hkn
  field_simp

theorem jet_sub (hf : AnalyticAt ℂ f (z,0)) (hg : AnalyticAt ℂ g (z,0)) :
    evaluate z (jet (f - g)) = evaluate z (jet f) - evaluate z (jet g) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_evaluate, map_sub, coeff_evaluate, coeff_evaluate]
  simp only [jet, coeff_mk]
  change iteratedDeriv n ((fun t ↦ f (z,t)) - (fun t ↦ g (z,t))) 0 / _ = _
  rw [iteratedDeriv_sub hf.curry_right.contDiffAt hg.curry_right.contDiffAt, sub_div]

theorem jet_jac {H : Plane → Plane} (h : AnalyticAt ℂ H (z,0)) :
    evaluate z (jet (jac H)) =
      evaluate z (jacobian (jet (Prod.fst ∘ H)) (jet (Prod.snd ∘ H))) := by
  let f := Prod.fst ∘ H
  let g := Prod.snd ∘ H
  have hf : AnalyticAt ℂ f (z,0) := analyticAt_fst.comp h
  have hg : AnalyticAt ℂ g (z,0) := analyticAt_snd.comp h
  have he : jac H =ᶠ[𝓝 (z,0)]
      partialAt (0,1) g * partialAt (1,0) f - partialAt (1,0) g * partialAt (0,1) f := by
    filter_upwards [h.eventually_analyticAt] with p hp
    simp only [jac, f, g, partialAt, Pi.sub_apply, Pi.mul_apply, Function.comp_def,
      hp.differentiableAt.hasFDerivAt.fst.fderiv, hp.differentiableAt.hasFDerivAt.snd.fderiv,
      ContinuousLinearMap.comp_apply]
    rw [mul_comm]
    rfl
  rw [evaluate_eq_iff.mpr (jet_congr he),
    jet_sub ((analytic_partialAt _ hg).mul (analytic_partialAt _ hf))
      ((analytic_partialAt _ hg).mul (analytic_partialAt _ hf)), jet_mul (analytic_partialAt _ hg)
      (analytic_partialAt _ hf), jet_mul (analytic_partialAt _ hg) (analytic_partialAt _ hf),
    jacobian, map_sub, map_mul, map_mul, evaluate_eq_iff.mpr (jet_vertical hg),
    evaluate_eq_iff.mpr (jet_horizontal hf), evaluate_eq_iff.mpr (jet_horizontal hg),
    evaluate_eq_iff.mpr (jet_vertical hf)]

end Series

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S}

theorem Glues.jet_equation (h : Glues g.S Ω)
    (i j : g.Chart) (l : ℤ × ℤ) {z : ℂ} (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) :
    let Z := jet (Prod.fst ∘ change i j)
    let T := jet (Prod.snd ∘ change i j)
    sameAt z (X * pull Z T (jet (rep (Ω j).val)) * jacobian Z T)
      (T * jet (rep (Ω i).val)) := by
  let H := change i j
  have ha := change_analytic i j l z hi hj
  have he := change_axis i j l z hi hj
  have hi' := analyticOnNhd_rep (Ω i).val (z,0) ⟨hi, rfl⟩
  have hj' := analyticOnNhd_rep (Ω j).val (d.shift l z,0) ⟨hj, rfl⟩
  have hcomp : AnalyticAt ℂ (rep (Ω j).val ∘ H) (z,0) := hj'.comp_of_eq ha he
  have eq : Prod.snd * (rep (Ω j).val ∘ H) * jac H =ᶠ[𝓝 (z,0)]
      (Prod.snd ∘ H) * rep (Ω i).val := h i j l z hi hj
  have e := evaluate_eq_iff.mpr (jet_congr eq)
  rw [jet_mul (analyticAt_snd.mul hcomp) (jac_analytic ha), jet_mul analyticAt_snd hcomp,
    jet_mul (analyticAt_snd.comp ha) hi', jet_jac ha, jet_snd,
    evaluate_eq_iff.mpr (jet_comp_alongTransition hj' ha he)] at e
  apply evaluate_eq_iff.mp
  rw [map_mul, map_mul, map_mul]
  exact e

end EllipticNeighborhoods
