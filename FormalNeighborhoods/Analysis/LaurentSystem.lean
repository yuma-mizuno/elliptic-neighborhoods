module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Meromorphic.LaurentSeries
public import TauCeti.RingTheory.HahnSeries.Map

/-!
# Rational Laurent solutions of analytic matrix equations

A square analytic matrix invertible at zero determines a meromorphic solution
for each meromorphic right-hand side. Rational Laurent data give a rational
Laurent expansion of that solution.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open Filter Function Matrix TauCeti.meromorphicGerms
open scoped Topology

/-- Inclusion of rational Laurent series into complex Laurent series. -/
abbrev rationalLaurent : LaurentSeries ℚ →+* LaurentSeries ℂ :=
  HahnSeries.mapRingHom (algebraMap ℚ ℂ)

theorem rationalLaurent_coeff (x : LaurentSeries ℚ) (n : ℤ) :
    (rationalLaurent x).coeff n = (x.coeff n : ℂ) :=
  HahnSeries.coeff_mapRingHom (algebraMap ℚ ℂ) x n

private theorem det_meromorphicAt {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℂ → Matrix n n ℂ} (hA : ∀ i j, MeromorphicAt (fun t ↦ A t i j) 0) :
    MeromorphicAt (fun t ↦ (A t).det) 0 := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact MeromorphicAt.fun_sum fun σ _ ↦
    (MeromorphicAt.const _ _).mul (MeromorphicAt.fun_prod fun i _ ↦ hA (σ i) i)

private theorem det_continuousAt {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℂ → Matrix n n ℂ} (hA : ∀ i j, AnalyticAt ℂ (fun t ↦ A t i j) 0) :
    ContinuousAt (fun t ↦ (A t).det) 0 := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  let term (σ : Equiv.Perm n) (t : ℂ) : ℂ := ↑↑(Equiv.Perm.sign σ) * ∏ i, A t (σ i) i
  have hterm (σ : Equiv.Perm n) : AnalyticAt ℂ (term σ) 0 :=
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦ hA (σ i) i)
  exact ((Finset.analyticAt_sum Finset.univ fun σ _ ↦ hterm σ).congr
    (Filter.Eventually.of_forall fun t ↦ by simp only [Finset.sum_apply, term])).continuousAt

private theorem solution_meromorphicAt {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℂ → Matrix n n ℂ} {r x : ℂ → n → ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun t ↦ A t i j) 0)
    (hD : (A 0).det ≠ 0) (hr : ∀ i, MeromorphicAt (fun t ↦ r t i) 0)
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), A t *ᵥ x t = r t) (i : n) :
    MeromorphicAt (fun t ↦ x t i) 0 := by
  have hM : MeromorphicAt (fun t ↦ ((A t).updateCol i (r t)).det) 0 := by
    apply det_meromorphicAt
    intro j k
    by_cases hk : k = i
    · subst k
      simpa only [Matrix.updateCol_apply, ite_true] using hr j
    · simpa only [Matrix.updateCol_apply, ite_eq_right hk] using (hA j k).meromorphicAt
  apply (hM.div (det_meromorphicAt fun j k ↦ (hA j k).meromorphicAt)).congr
  filter_upwards [he, (det_continuousAt hA).eventually_ne hD |>.filter_mono nhdsWithin_le_nhds]
    with t ht hdt
  have hunit := isUnit_iff_ne_zero.mpr hdt
  have hcr := Matrix.det_smul_inv_mulVec_eq_cramer (A t) (r t) hunit
  rw [← ht, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at hcr
  have hi := congrFun hcr i
  rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hi
  exact ((eq_div_iff hdt).mpr (by simpa only [ht, mul_comm] using hi)).symm

private theorem germ_matrix_mulVec {n : Type*} [Fintype n]
    {A : ℂ → Matrix n n ℂ} {r x : ℂ → n → ℂ}
    (hA : ∀ i j, MeromorphicAt (fun t ↦ A t i j) 0)
    (hr : ∀ i, MeromorphicAt (fun t ↦ r t i) 0)
    (hx : ∀ i, MeromorphicAt (fun t ↦ x t i) 0)
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), A t *ᵥ x t = r t) :
    (fun i j ↦ mk (fun t ↦ A t i j) (hA i j)) *ᵥ (fun i ↦ mk (fun t ↦ x t i) (hx i)) =
      fun i ↦ mk (fun t ↦ r t i) (hr i) := by
  funext i
  apply Subtype.ext
  change (TauCeti.meromorphicGerms ℂ (0 : ℂ)).subtype
    (∑ j, mk (fun t ↦ A t i j) (hA i j) * mk (fun t ↦ x t j) (hx j)) = _
  simp only [map_sum, map_mul, Subring.subtype_apply, coe_mk, ← Germ.coe_mul]
  let g : (ℂ → ℂ) →+* Germ (𝓝[≠] (0 : ℂ)) ℂ := Germ.coeRingHom _
  change ∑ j, g ((fun t ↦ A t i j) * fun t ↦ x t j) = _
  rw [← map_sum g]
  exact Germ.coe_eq.mpr (he.mono fun t ht ↦ by
    simpa only [Finset.sum_apply, Pi.mul_apply, Matrix.mulVec, dotProduct] using congrFun ht i)

private theorem laurent_matrix_mulVec {n : Type*} [Fintype n]
    {A : ℂ → Matrix n n ℂ} {r x : ℂ → n → ℂ}
    (hA : ∀ i j, MeromorphicAt (fun t ↦ A t i j) 0)
    (hr : ∀ i, MeromorphicAt (fun t ↦ r t i) 0)
    (hx : ∀ i, MeromorphicAt (fun t ↦ x t i) 0)
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), A t *ᵥ x t = r t) :
    (fun i j ↦ laurentSeries 0 (mk (fun t ↦ A t i j) (hA i j))) *ᵥ
      (fun i ↦ laurentSeries 0 (mk (fun t ↦ x t i) (hx i))) =
      fun i ↦ laurentSeries 0 (mk (fun t ↦ r t i) (hr i)) := by
  funext i
  let G : Matrix n n (TauCeti.meromorphicGerms ℂ 0) := fun j k ↦ mk (fun t ↦ A t j k) (hA j k)
  let v : n → TauCeti.meromorphicGerms ℂ 0 := fun j ↦ mk (fun t ↦ x t j) (hx j)
  let L := (laurentSeries (0 : ℂ)).toRingHom
  change (G.map L *ᵥ (L ∘ v)) i = _
  rw [← L.map_mulVec]
  exact congrArg (fun y : n → TauCeti.meromorphicGerms ℂ 0 ↦ laurentSeries 0 (y i))
    (germ_matrix_mulVec hA hr hx he)

/-- Analytic, invertible constant term and rational coefficient data suffice to
recover both meromorphy and the arithmetic Laurent expansion of the solution. -/
theorem rational_laurent_solution {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℂ → Matrix n n ℂ} {r x : ℂ → n → ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun t ↦ A t i j) 0) (hD : (A 0).det ≠ 0)
    (hr : ∀ i, MeromorphicAt (fun t ↦ r t i) 0)
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), A t *ᵥ x t = r t)
    (P : Matrix n n (LaurentSeries ℚ)) (s : n → LaurentSeries ℚ) (hP : P.det ≠ 0)
    (hAP : ∀ i j, laurentSeries 0 (mk (fun t ↦ A t i j) (hA i j).meromorphicAt) =
      rationalLaurent (P i j))
    (hrs : ∀ i, laurentSeries 0 (mk (fun t ↦ r t i) (hr i)) = rationalLaurent (s i)) :
    ∃ hx : ∀ i, MeromorphicAt (fun t ↦ x t i) 0,
      ∀ i, laurentSeries 0 (mk (fun t ↦ x t i) (hx i)) =
        rationalLaurent ((P⁻¹ *ᵥ s) i) := by
  let hx := solution_meromorphicAt hA hD hr he
  refine ⟨hx, ?_⟩
  let L : n → LaurentSeries ℂ := fun i ↦ laurentSeries 0 (mk (fun t ↦ x t i) (hx i))
  let Y : n → LaurentSeries ℂ := rationalLaurent ∘ (P⁻¹ *ᵥ s)
  have hEqu : (P.map rationalLaurent) *ᵥ L = rationalLaurent ∘ s := by
    change (fun i j ↦ rationalLaurent (P i j)) *ᵥ _ = fun i ↦ rationalLaurent (s i)
    simpa only [hAP, hrs] using laurent_matrix_mulVec (fun i j ↦ (hA i j).meromorphicAt) hr hx he
  have hY : (P.map rationalLaurent) *ᵥ Y = rationalLaurent ∘ s := by
    funext j
    rw [← rationalLaurent.map_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP),
      Matrix.one_mulVec]
    rfl
  have hdet : IsUnit (P.map rationalLaurent).det := by
    change IsUnit (rationalLaurent.mapMatrix P).det
    rw [← rationalLaurent.map_det]
    exact (isUnit_iff_ne_zero.mpr hP).map rationalLaurent
  have hInj : Injective (P.map rationalLaurent).mulVec := by
    intro v w h
    have h' := congrArg (fun v ↦ (P.map rationalLaurent)⁻¹ *ᵥ v) h
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] using h'
  exact congrFun (hInj (hEqu.trans hY.symm))

end FormalNeighborhoods
