module

public import FormalNeighborhoods.DegreeNine.LiftCriterion
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Analytic.Constructions

/-!
# Local linear systems for analytic wall rows

A vector determined locally by a holomorphic matrix equation is analytic
where the coefficient matrix is invertible. A spanning family of bracket
rows supplies enough equations for this criterion.
-/

public section
noncomputable section
namespace DegreeNine

open Filter Matrix
open scoped Topology

private theorem det_analyticAt {n : Type*} [Fintype n] [DecidableEq n]
    {τ : ℂ} {A : ℂ → Matrix n n ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun t ↦ A t i j) τ) :
    AnalyticAt ℂ (fun t ↦ (A t).det) τ := by
  simp only [Matrix.det_apply]
  let term (σ : Equiv.Perm n) (t : ℂ) : ℂ := Equiv.Perm.sign σ • ∏ i, A t (σ i) i
  have hterm (σ : Equiv.Perm n) : AnalyticAt ℂ (term σ) τ := by
    simp only [term, Units.smul_def, zsmul_eq_mul]
    exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦ hA (σ i) i)
  exact (Finset.analyticAt_sum Finset.univ fun σ _ ↦ hterm σ).congr
    (Filter.Eventually.of_forall fun t ↦ by simp only [Finset.sum_apply, term])

private theorem analyticAt_square_solution {n : Type*} [Fintype n] [DecidableEq n]
    {τ : ℂ} {A : ℂ → Matrix n n ℂ} {r x : ℂ → n → ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun t ↦ A t i j) τ)
    (hr : ∀ i, AnalyticAt ℂ (fun t ↦ r t i) τ) (hd : (A τ).det ≠ 0)
    (he : ∀ᶠ t in 𝓝 τ, (A t) *ᵥ x t = r t) (i : n) :
    AnalyticAt ℂ (fun t ↦ x t i) τ := by
  have hD := det_analyticAt hA
  have hc : AnalyticAt ℂ (fun t ↦ ((A t).updateCol i (r t)).det) τ := by
    refine det_analyticAt fun j k ↦ ?_
    by_cases hk : k = i
    · subst k
      simpa [Matrix.updateCol_apply] using hr j
    · simpa only [Matrix.updateCol_apply, ite_eq_right hk] using hA j k
  apply (analyticAt_congr (g := fun t ↦ ((A t).updateCol i (r t)).det / (A t).det) ?_).mpr
    (hc.div hD hd)
  filter_upwards [he, hD.continuousAt.eventually_ne hd] with t ht hdt
  have hunit := isUnit_iff_ne_zero.mpr hdt
  have hcr := Matrix.det_smul_inv_mulVec_eq_cramer (A t) (r t) hunit
  rw [← ht, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at hcr
  have hi := congrFun hcr i
  rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hi
  exact (eq_div_iff hdt).mpr (by simpa only [ht, mul_comm] using hi)

/-- Local analyticity of a solution to a finite linear system whose coefficient matrix
has full column rank at the point. The system may have more rows than columns. -/
theorem analyticAt_of_eventually_matrix_mulVec {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {τ : ℂ} {A : ℂ → Matrix m n ℂ} {r : ℂ → m → ℂ}
    {x : ℂ → n → ℂ} (hA : ∀ i j, AnalyticAt ℂ (fun t ↦ A t i j) τ)
    (hr : ∀ i, AnalyticAt ℂ (fun t ↦ r t i) τ)
    (hinj : Function.Injective ((A τ).mulVec))
    (he : ∀ᶠ t in 𝓝 τ, (A t) *ᵥ x t = r t) (i : n) :
    AnalyticAt ℂ (fun t ↦ x t i) τ := by
  let L := (A τ).mulVecLin
  let B := L.leftInverse.toMatrix'
  have hL : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hBA : B * A τ = 1 := by
    apply Matrix.mulVec_injective
    funext y
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, LinearMap.toMatrix'_mulVec]
    exact LinearMap.leftInverse_apply_of_inj hL y
  have hBA' (j k : n) : AnalyticAt ℂ (fun t ↦ (B * A t) j k) τ := by
    change AnalyticAt ℂ (fun t ↦ ∑ l, B j l * A t l k) τ
    have hsum := Finset.analyticAt_sum Finset.univ (f := fun l t ↦ B j l * A t l k)
      fun l _ ↦ analyticAt_const.mul (hA l k)
    exact hsum.congr (Filter.Eventually.of_forall fun t ↦ by simp only [Finset.sum_apply])
  have hBr' (j : n) : AnalyticAt ℂ (fun t ↦ (B *ᵥ r t) j) τ := by
    change AnalyticAt ℂ (fun t ↦ ∑ l, B j l * r t l) τ
    have hsum := Finset.analyticAt_sum Finset.univ (f := fun l t ↦ B j l * r t l)
      fun l _ ↦ analyticAt_const.mul (hr l)
    exact hsum.congr (Filter.Eventually.of_forall fun t ↦ by simp only [Finset.sum_apply])
  refine analyticAt_square_solution hBA' hBr' (by simp [hBA]) (he.mono fun t ht ↦ ?_) i
  rw [← Matrix.mulVec_mulVec, ht]

/-- Analytic dependence of each reconstructed row follows from analytic local
obstruction systems of full column rank for the positive heights. -/
theorem analytic_wall_rows_of_local_systems
    (systems : ∀ m, 2 ≤ m → ∀ τ, 0 < τ.im →
      (∀ j < m, ∀ k : Fin (9*j), AnalyticAt ℂ (fun t ↦ walls t j k) τ) →
      ∃ (N : ℕ) (A : ℂ → Matrix (Fin N) (Fin (9*m)) ℂ) (r : ℂ → Fin N → ℂ),
        (∀ i j, AnalyticAt ℂ (fun t ↦ A t i j) τ) ∧ (∀ i, AnalyticAt ℂ (fun t ↦ r t i) τ) ∧
        Function.Injective (A τ).mulVec ∧ (∀ᶠ t in 𝓝 τ, A t *ᵥ walls t m = r t)) :
    ∀ m (k : Fin (9*m)) τ, 0 < τ.im → AnalyticAt ℂ (fun t ↦ walls t m k) τ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro k τ hτ
    rcases m with _ | m
    · exact Fin.elim0 k
    rcases m with _ | m
    · have hpos : ∀ᶠ t in 𝓝 τ, 0 < t.im := (Complex.continuous_im.continuousAt.eventually
        (Ioi_mem_nhds hτ))
      apply (analyticAt_congr (g := fun _ ↦ seed k) ?_).mpr analyticAt_const
      exact hpos.mono fun t ht ↦ by simp [walls, ht, build]
    · obtain ⟨N, A, r, hA, hr, hinj, he⟩ :=
        systems (m+2) (by omega) τ hτ (fun j hj k ↦ ih j hj k τ hτ)
      exact analyticAt_of_eventually_matrix_mulVec hA hr hinj he k

theorem holomorphic_of_local_systems
    (systems : ∀ m, 2 ≤ m → ∀ τ, 0 < τ.im →
      (∀ j < m, ∀ k : Fin (9*j), AnalyticAt ℂ (fun t ↦ walls t j k) τ) →
      ∃ (N : ℕ) (A : ℂ → Matrix (Fin N) (Fin (9*m)) ℂ) (r : ℂ → Fin N → ℂ),
        (∀ i j, AnalyticAt ℂ (fun t ↦ A t i j) τ) ∧ (∀ i, AnalyticAt ℂ (fun t ↦ r t i) τ) ∧
        Function.Injective (A τ).mulVec ∧ (∀ᶠ t in 𝓝 τ, A t *ᵥ walls t m = r t))
    (m : ℕ) (k : Fin m) :
    DifferentiableOn ℂ (fun τ ↦ g τ m k) UpperHalfPlane.upperHalfPlaneSet := by
  let j : Fin (9*m) := ⟨3*k.val, by have := k.isLt; omega⟩
  intro τ hτ
  have hw := analytic_wall_rows_of_local_systems systems m j τ hτ
  have he : (fun t ↦ g t m k) = fun t ↦ walls t m j := by
    funext t
    unfold g
    rw [show (3 : ℤ) * (k.val : ℤ) = ((3*k.val : ℕ) : ℤ) by push_cast; rfl]
    exact atIndex_nat_lt (walls t m) j.isLt
  rw [he]
  exact hw.differentiableAt.differentiableWithinAt

end DegreeNine
