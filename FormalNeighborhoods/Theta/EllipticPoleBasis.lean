module

public import FormalNeighborhoods.Theta.Bracket.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Theta sections from elliptic functions with prescribed poles

Multiplication by the distinguished degree-one theta section cancels the poles.
The analytic representative is constructed by meromorphic normalization.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.EllipticPoleBasis

open Filter Complex UpperHalfPlane
open scoped Topology PeriodPair

/-- The zero of the degree-one theta section modulo the period lattice. -/
def pole (τ : ℍ) : ℂ := (1 + (τ : ℂ))/2

/-- The degree-one theta section used to remove poles. -/
abbrev thetaOne (τ : ℍ) : ℂ → ℂ := fun z ↦ jacobiTheta₂ z τ

/-- The translated Weierstrass function has its double poles at the theta zeros. -/
def X (τ : ℍ) (z : ℂ) : ℂ := ℘[τ.periodPair] (z - pole τ)

/-- Half the translated Weierstrass derivative. -/
def Y (τ : ℍ) (z : ℂ) : ℂ := ℘'[τ.periodPair] (z - pole τ) / 2

theorem thetaOne_analytic (τ : ℍ) (z : ℂ) : AnalyticAt ℂ (thetaOne τ) z :=
  (TauCeti.mem_thetaSections_iff.mp (TauCeti.jacobiTheta₂_mem_thetaSections τ)).1.analyticAt z

private theorem thetaOne_eq_three (τ : ℍ) (z : ℂ) :
    TauCeti.jacobiThetaThree ((Real.pi : ℂ) * z) τ = thetaOne τ z := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [TauCeti.jacobiThetaThree_def, mul_div_cancel_left₀ z hp]

theorem thetaOne_zero_iff (τ : ℍ) (z : ℂ) :
    thetaOne τ z = 0 ↔ z - pole τ ∈ τ.periodPair.lattice := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← thetaOne_eq_three, TauCeti.jacobiThetaThree_eq_zero_iff τ.im_pos, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, h⟩
    rw [mul_comm (Real.pi : ℂ) z] at h
    have he := mul_right_cancel₀ hp h
    exact ⟨n, m, by simp only [periodPair_ω₁, periodPair_ω₂, mul_one]; rw [he]; unfold pole; ring⟩
  · rintro ⟨n, m, h⟩
    refine ⟨m, n, ?_⟩
    simp only [periodPair_ω₁, periodPair_ω₂, mul_one, pole] at h
    linear_combination -(Real.pi : ℂ) * h

theorem thetaOne_order_of_zero (τ : ℍ) (z : ℂ) (hz : thetaOne τ z = 0) :
    meromorphicOrderAt (thetaOne τ) z = 1 := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h₃ : TauCeti.jacobiThetaThree ((Real.pi : ℂ)*z) τ = 0 :=
    (thetaOne_eq_three τ z).trans hz
  have hD₃ := TauCeti.deriv_jacobiThetaThree_ne_zero_of_eq_zero τ.im_pos h₃
  have hD : HasDerivAt (thetaOne τ)
      (deriv (fun z ↦ TauCeti.jacobiThetaThree z τ) ((Real.pi : ℂ)*z) * Real.pi) z := by
    have h := (TauCeti.differentiable_jacobiThetaThree τ.im_pos ((Real.pi : ℂ)*z)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul (Real.pi : ℂ))
    simpa only [Function.comp_def, id_eq, mul_one, thetaOne_eq_three] using h
  rw [(thetaOne_analytic τ z).meromorphicOrderAt_eq,
    (thetaOne_analytic τ z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
      (by rw [hD.deriv]; exact mul_ne_zero hD₃ hp)]
  rfl

theorem thetaOne_eventually_ne_zero (τ : ℍ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, thetaOne τ w ≠ 0 := by
  by_cases hz : thetaOne τ z = 0
  · apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (thetaOne_analytic τ z).meromorphicAt).mp
    simp [thetaOne_order_of_zero τ z hz]
  · exact ((thetaOne_analytic τ z).continuousAt.eventually_ne hz).filter_mono nhdsWithin_le_nhds

/-- Equality of entire functions can be checked away from the zero set of `thetaOne`. -/
theorem evaluate_eq_off (τ : UpperHalfPlane) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (he : ∀ z, thetaOne τ z ≠ 0 → f z = g z) : f = g := by
  obtain ⟨w, hw⟩ := (thetaOne_eventually_ne_zero τ (pole τ)).exists
  have heq : f =ᶠ[𝓝 w] g := by
    filter_upwards [(thetaOne_analytic τ w).continuousAt.eventually_ne hw] with z hz
    exact he z hz
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  exact hfa.eq_of_eventuallyEq (fun z _ ↦ hg.analyticAt z) heq

theorem X_meromorphic (τ : ℍ) : Meromorphic (X τ) := by
  intro z
  exact MeromorphicAt.comp_analyticAt (g := fun w ↦ w - pole τ)
    (τ.periodPair.meromorphic_weierstrassP (z-pole τ)) (by fun_prop)

theorem Y_meromorphic (τ : ℍ) : Meromorphic (Y τ) := by
  intro z
  exact (MeromorphicAt.comp_analyticAt (g := fun w ↦ w - pole τ)
    (τ.periodPair.meromorphic_derivWeierstrassP (z-pole τ)) (by fun_prop)).div (MeromorphicAt.const _ _)

theorem X_analytic_off (τ : ℍ) {z : ℂ} (hz : thetaOne τ z ≠ 0) : AnalyticAt ℂ (X τ) z :=
  (τ.periodPair.analyticOnNhd_weierstrassP (z-pole τ) ((thetaOne_zero_iff τ z).not.mp hz)).comp
    (f := fun w : ℂ ↦ w - pole τ) (x := z) (by fun_prop)

theorem Y_analytic_off (τ : ℍ) {z : ℂ} (hz : thetaOne τ z ≠ 0) : AnalyticAt ℂ (Y τ) z :=
  ((τ.periodPair.analyticOnNhd_derivWeierstrassP (z-pole τ)
    ((thetaOne_zero_iff τ z).not.mp hz)).comp
      (f := fun w : ℂ ↦ w - pole τ) (x := z) (by fun_prop)).div_const

theorem X_periodic (τ : ℍ) (l : τ.periodPair.lattice) : Function.Periodic (X τ) l := by
  intro z
  rw [X, show z + (l : ℂ) - pole τ = (z - pole τ) + l by ring,
    τ.periodPair.weierstrassP_add_coe]
  rfl

theorem Y_periodic (τ : ℍ) (l : τ.periodPair.lattice) : Function.Periodic (Y τ) l := by
  intro z
  rw [Y, show z + (l : ℂ) - pole τ = (z - pole τ) + l by ring,
    τ.periodPair.derivWeierstrassP_add_coe]
  rfl

theorem X_order (τ : ℍ) {z : ℂ} (hz : thetaOne τ z = 0) :
    meromorphicOrderAt (X τ) z = -2 := by
  have hl := (thetaOne_zero_iff τ z).mp hz
  unfold X
  rw [meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt]
  exact τ.periodPair.order_weierstrassP _ hl

theorem Y_order (τ : ℍ) {z : ℂ} (hz : thetaOne τ z = 0) :
    meromorphicOrderAt (Y τ) z = -3 := by
  have hl := (thetaOne_zero_iff τ z).mp hz
  have ho : meromorphicOrderAt ℘'[τ.periodPair] (z-pole τ) = -3 := by
    rw [← τ.periodPair.deriv_weierstrassP, meromorphicOrderAt_deriv_eq_sub_one (n := -2) (by norm_num)
      ((τ.periodPair.order_weierstrassP _ hl).trans (by decide))]
    decide
  change meromorphicOrderAt ((fun w ↦ ℘'[τ.periodPair] (w - pole τ)) / 2) z = _
  rw [meromorphicOrderAt_div, meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt, ho]
  · norm_num
  · exact MeromorphicAt.comp_analyticAt (g := fun w ↦ w - pole τ)
      (τ.periodPair.meromorphic_derivWeierstrassP (z-pole τ)) (by fun_prop)
  · exact MeromorphicAt.const _ _

/-- Extend the product of a power of the theta section with a meromorphic function. -/
def extend (τ : ℍ) (d : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (fun z ↦ thetaOne τ z ^ d * f z) Set.univ

private theorem raw_meromorphic (τ : ℍ) (d : ℕ) {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (fun z ↦ thetaOne τ z ^ d * f z) :=
  fun z ↦ ((thetaOne_analytic τ z).meromorphicAt.pow d).mul (hf z)

theorem extend_eq_of_analytic (τ : ℍ) (d : ℕ) {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (hz : AnalyticAt ℂ f z) : extend τ d f z = thetaOne τ z ^ d * f z := by
  rw [extend, toMeromorphicNFOn_eq_toMeromorphicNFAt (meromorphicOn_univ.mpr (raw_meromorphic τ d hf))
    (Set.mem_univ _)]
  have ha := ((thetaOne_analytic τ z).pow d).mul hz
  change toMeromorphicNFAt ((thetaOne τ)^d * f) z z = _
  rw [toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt]
  rfl

theorem extend_order (τ : ℍ) (d : ℕ) {f : ℂ → ℂ} (hf : Meromorphic f) (z : ℂ) :
    meromorphicOrderAt (extend τ d f) z = d * meromorphicOrderAt (thetaOne τ) z + meromorphicOrderAt f z := by
  rw [extend, meromorphicOrderAt_congr
    ((meromorphicOn_univ.mpr (raw_meromorphic τ d hf)).toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ _))]
  change meromorphicOrderAt ((thetaOne τ)^d * f) z = _
  rw [meromorphicOrderAt_mul ((thetaOne_analytic τ z).meromorphicAt.pow d) (hf z),
    meromorphicOrderAt_pow (thetaOne_analytic τ z).meromorphicAt]

theorem extend_analytic (τ : ℍ) (d : ℕ) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hoff : ∀ z, thetaOne τ z ≠ 0 → AnalyticAt ℂ f z)
    (hord : ∀ z, thetaOne τ z = 0 → ↑(-(d : ℤ)) ≤ meromorphicOrderAt f z) :
    ∀ z, AnalyticAt ℂ (extend τ d f) z := by
  intro z
  have hn := meromorphicNFOn_toMeromorphicNFOn (fun z ↦ thetaOne τ z ^ d * f z) Set.univ
    (Set.mem_univ z)
  apply hn.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  change 0 ≤ meromorphicOrderAt (extend τ d f) z
  rw [extend_order τ d hf]
  by_cases hz : thetaOne τ z = 0
  · rw [thetaOne_order_of_zero τ z hz, mul_one]
    have h := add_le_add_left (hord z hz) (d : WithTop ℤ)
    simpa [add_comm] using h
  · have ho : meromorphicOrderAt (thetaOne τ) z = 0 := by
      rw [(thetaOne_analytic τ z).meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (.inr hz)]
      rfl
    rw [ho, mul_zero, zero_add]
    exact (hoff z hz).meromorphicOrderAt_nonneg

theorem extend_mem_thetaSections (τ : ℍ) (d : ℕ) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hoff : ∀ z, thetaOne τ z ≠ 0 → AnalyticAt ℂ f z)
    (hord : ∀ z, thetaOne τ z = 0 → ↑(-(d : ℤ)) ≤ meromorphicOrderAt f z)
    (hp : ∀ l : τ.periodPair.lattice, Function.Periodic f l) :
    extend τ d f ∈ TauCeti.thetaSections d τ 0 0 := by
  have ha := extend_analytic τ d hf hoff hord
  refine TauCeti.mem_thetaSections_iff_differentiable_and_forall_add_eq_thetaFactor_mul.mpr
    ⟨fun z ↦ (ha z).differentiableAt, ?_⟩
  intro m n z
  let l : τ.periodPair.lattice := ⟨(m : ℂ) + n * (τ : ℂ), by
    simpa only [add_comm] using intCast_mul_add_intCast_mem_lattice_periodPair τ n m⟩
  let G (j : ℕ) (w : ℂ) := TauCeti.thetaFactor (j : ℤ) τ 0 0 m n w
  have hG (w : ℂ) : G 1 w ^ d = G d w := by
    simp only [G, TauCeti.thetaFactor_def, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hshift (w) : thetaOne τ (w + (l : ℂ)) = G 1 w * thetaOne τ w := by
    simpa only [l, G, add_assoc, Nat.cast_one] using
      TauCeti.add_eq_thetaFactor_mul_of_mem_thetaSections (TauCeti.jacobiTheta₂_mem_thetaSections τ) m n w
  have hFun₁ : AnalyticOnNhd ℂ (fun w ↦ extend τ d f (w + (l : ℂ))) Set.univ :=
    fun w _ ↦ (ha _).comp (by fun_prop)
  have hFun₂ : AnalyticOnNhd ℂ (fun w ↦ G d w * extend τ d f w) Set.univ := by
    intro w _
    have hGa : AnalyticAt ℂ (G d) w := by
      apply Differentiable.analyticAt
      simp only [G, TauCeti.thetaFactor_def]
      fun_prop
    exact hGa.mul (ha w)
  obtain ⟨w, hw⟩ := (thetaOne_eventually_ne_zero τ z).exists
  have hnear : ∀ᶠ v in 𝓝 w, thetaOne τ v ≠ 0 :=
    (thetaOne_analytic τ w).continuousAt.eventually_ne hw
  have he := hFun₁.eq_of_eventuallyEq hFun₂ (z₀ := w) (by
    filter_upwards [hnear] with v hv
    have hv' : thetaOne τ (v + (l : ℂ)) ≠ 0 := by
      rw [hshift]
      exact mul_ne_zero (TauCeti.thetaFactor_ne_zero m n v) hv
    rw [extend_eq_of_analytic τ d hf (hoff _ hv'), extend_eq_of_analytic τ d hf (hoff _ hv),
      hshift, hp l v, mul_pow, hG]
    ring)
  simpa only [l, G, add_assoc] using congrFun he z

/-- A Weierstrass monomial of pole order `2*i + 3*j`. -/
def monomial (τ : ℍ) (i j : ℕ) : ℂ → ℂ := X τ ^ i * Y τ ^ j

theorem monomial_meromorphic (τ : ℍ) (i j : ℕ) : Meromorphic (monomial τ i j) :=
  fun z ↦ ((X_meromorphic τ z).pow i).mul ((Y_meromorphic τ z).pow j)

theorem monomial_analytic_off (τ : ℍ) (i j : ℕ) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    AnalyticAt ℂ (monomial τ i j) z :=
  ((X_analytic_off τ hz).pow i).mul ((Y_analytic_off τ hz).pow j)

theorem monomial_order (τ : ℍ) (i j : ℕ) {z : ℂ} (hz : thetaOne τ z = 0) :
    meromorphicOrderAt (monomial τ i j) z = ↑(-(2*(i : ℤ) + 3*(j : ℤ))) := by
  have hx := X_meromorphic τ z
  have hy := Y_meromorphic τ z
  rw [monomial, meromorphicOrderAt_mul (hx.pow _) (hy.pow _), meromorphicOrderAt_pow hx,
    meromorphicOrderAt_pow hy, X_order τ hz, Y_order τ hz]
  change (((i : ℤ) : WithTop ℤ) * ((-2 : ℤ) : WithTop ℤ) +
    ((j : ℤ) : WithTop ℤ) * ((-3 : ℤ) : WithTop ℤ)) = _
  rw [← WithTop.coe_mul, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_inj]
  ring

theorem monomial_periodic (τ : ℍ) (i j : ℕ) (l : τ.periodPair.lattice) :
    Function.Periodic (monomial τ i j) l := by
  intro z
  simp [monomial, X_periodic τ l z, Y_periodic τ l z]

/-- The theta section corresponding to a Weierstrass monomial of allowed pole order. -/
def monomialSection (τ : ℍ) (d i j : ℕ) (h : 2*i+3*j ≤ d) :
    TauCeti.thetaSections d τ 0 0 :=
  ⟨extend τ d (monomial τ i j), extend_mem_thetaSections τ d (monomial_meromorphic τ i j)
    (fun _ hz ↦ monomial_analytic_off τ i j hz)
    (fun _ hz ↦ by rw [monomial_order τ i j hz]; norm_cast; omega)
    (monomial_periodic τ i j)⟩

theorem monomialSection_apply (τ : ℍ) (d i j : ℕ) (h : 2*i+3*j ≤ d)
    {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    (monomialSection τ d i j h).val z = thetaOne τ z ^ d * monomial τ i j z :=
  extend_eq_of_analytic τ d (monomial_meromorphic τ i j) (monomial_analytic_off τ i j hz)

theorem monomialSection_order (τ : ℍ) (d i j : ℕ) (h : 2*i+3*j ≤ d)
    {z : ℂ} (hz : thetaOne τ z = 0) :
    meromorphicOrderAt (monomialSection τ d i j h).val z =
      ↑((d : ℤ) - (2*(i : ℤ)+3*(j : ℤ))) := by
  change meromorphicOrderAt (extend τ d (monomial τ i j)) z = _
  rw [extend_order τ d (monomial_meromorphic τ i j),
    thetaOne_order_of_zero τ z hz, mul_one, monomial_order τ i j hz]
  change ((d : ℤ) : WithTop ℤ) + ((-(2*(i : ℤ)+3*(j : ℤ)) : ℤ) : WithTop ℤ) = _
  rw [← WithTop.coe_add, sub_eq_add_neg]

theorem pole_is_zero (τ : ℍ) : thetaOne τ (pole τ) = 0 :=
  (thetaOne_zero_iff τ _).mpr (by simp)

theorem exists_monomialSection_of_pole_order (τ : ℍ) (d r : ℕ) (hr : r ≤ d) (hr₁ : r ≠ 1) :
    ∃ B : TauCeti.thetaSections d τ 0 0, meromorphicOrderAt B.val (pole τ) = ↑((d : ℤ)-r) := by
  have hinteger : ∃ i j : ℕ, 2*i+3*j = r := by
    by_cases h : r % 2 = 0
    · exact ⟨r/2, 0, by omega⟩
    · exact ⟨(r-3)/2, 1, by omega⟩
  obtain ⟨i, j, rfl⟩ := hinteger
  refine ⟨monomialSection τ d i j hr, ?_⟩
  rw [monomialSection_order _ _ _ _ _ (pole_is_zero τ)]
  push_cast
  rfl

end FormalNeighborhoods.EllipticPoleBasis
