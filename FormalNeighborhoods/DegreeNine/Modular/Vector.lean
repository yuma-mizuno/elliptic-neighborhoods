module

public import FormalNeighborhoods.DegreeNine.Completion.Component

/-!
# Vector modular laws for the diagonal completion

At a fixed height the scalar components form a vector with a diagonal
translation matrix and a finite Fourier matrix for inversion. The same
vector has real-analytic entries and uniform exponential cusp growth.
-/

public section
noncomputable section

namespace DegreeNine

open scoped ComplexConjugate BigOperators

/-- Both the holomorphic component and the normalized completion are identically one at height
one. -/
theorem first_component (τ u : ℂ) (hτ : 0 < τ.im) (hu : u.im < 0) :
    g τ 1 0 = 1 ∧ H 1 0 τ u = 1 := by
  rw [H_eq]
  exact ⟨congrFun (first_level τ u hτ hu).2 0, congrFun (first_level τ u hτ hu).1 0⟩

/-- At fixed height the diagonal is a vector of weight 3(m−1)/2.
The two matrices act on column vectors. The square root is principal.
These are transformation laws for the specified functions. -/
theorem vector_transformations (m : ℕ) (_hm : 0 < m) :
    let F (τ : UpperHalfPlane) (k : Fin m) := H m k τ (conj (τ : ℂ))
    let A := Matrix.diagonal (fun k : Fin m ↦
      Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ)^2 / (2*m) - (k.val : ℂ)/2)))
    let B := Matrix.of (fun k j : Fin m ↦
      (-1 : ℂ)^(m+1)/(Real.sqrt m : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (-(k.val : ℂ)*j.val/m)))
    (∀ i, AnalyticOnNhd ℝ (fun z : ℂ ↦ F (UpperHalfPlane.ofComplex z) i) {z : ℂ | 0 < z.im}) ∧
    (∀ τ : UpperHalfPlane, F (UpperHalfPlane.ofComplex ((τ : ℂ)+1)) = A.mulVec (F τ)) ∧
    (∀ τ : UpperHalfPlane, F (UpperHalfPlane.ofComplex (-1/(τ : ℂ))) =
      Complex.sqrt (-Complex.I*(τ : ℂ)) ^ (3*(m-1)) • B.mulVec (F τ)) ∧
    (∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ τ : UpperHalfPlane, |τ.re| ≤ R → 1 ≤ τ.im →
      ∀ i, ‖F τ i‖ ≤ Real.exp (C*τ.im)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k z hz
    have ha := (mock_component m k).1.diagonal z hz
    refine ha.congr ?_
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  · intro τ
    funext k
    have hu : (conj (τ : ℂ)).im < 0 := by simpa using τ.im_pos
    obtain ⟨_, hT, _, _, _⟩ := mock_component m k
    simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos (translate_im_pos τ.im_pos),
      Matrix.mulVec_diagonal, map_add, map_one] using hT τ (conj (τ : ℂ)) τ.im_pos hu
  · intro τ
    funext k
    have hu : (conj (τ : ℂ)).im < 0 := by simpa using τ.im_pos
    obtain ⟨_, _, hS, _, _⟩ := mock_component m k
    simp only [UpperHalfPlane.ofComplex_apply_of_im_pos (TauCeti.im_neg_one_div_pos τ.im_pos),
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum, Matrix.of_apply,
      map_div₀, map_neg, map_one]
    simpa only [Finset.mul_sum, mul_assoc] using hS τ (conj (τ : ℂ)) τ.im_pos hu
  · intro R _
    obtain ⟨C, hC, hGrowth⟩ := diagonal_cusp_growth m
    exact ⟨C, hC, fun τ _ hτ k ↦ by
      simpa only [H_eq, diagonal, UpperHalfPlane.coe_im] using hGrowth k τ hτ⟩

end DegreeNine
