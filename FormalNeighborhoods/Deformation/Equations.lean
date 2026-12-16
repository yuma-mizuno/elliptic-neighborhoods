module

public import FormalNeighborhoods.Deformation.Input
public import FormalNeighborhoods.Analytic.Weighted.Kernel

/-!
# Weights and specialization of deformation equations

A parameter of weight `m` multiplies a relation variation of weight lower by `m`. The weighted equations are homogeneous, and their boundary specialization recovers the original theta relations.
-/

public section
noncomputable section
namespace FormalNeighborhoods.Deformation
open MvPolynomial
variable {d : Data} {μ : ℝ} {m n : ℕ} {r k : ℕ}
variable (D : ThetaCone d r k)
variable {P : ParameterIndex d → Fin k → MvPolynomial (Fin r) ℂ}

open ThetaCone

/-- Each deformed equation is homogeneous of the weight of the original relation when the
transverse variable has weight one. -/
theorem equations_homogeneous (hP : ∀ i j, (weight i ≤ D.e j ∧
    IsWeightedHomogeneous D.w (P i j) (D.e j - weight i)) ∨ P i j = 0)
    (t : Params d) (j : Fin k) :
    IsWeightedHomogeneous (coneWeights D.w) (weightedDeformationEquations weight D.R P t j)
      (D.e j) := by
  refine (rename_weighted (w := coneWeights D.w) Sum.inr_injective (D.homogeneous j)).add
    (IsWeightedHomogeneous.sum _ _ _ (fun i _ ↦ ?_))
  rcases hP i j with ⟨hl,hh⟩|hz
  · have hs : IsWeightedHomogeneous (coneWeights D.w)
        (X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin r) ℂ) 1 :=
      isWeightedHomogeneous_X _ _ _
    have ht : IsWeightedHomogeneous (coneWeights D.w) (rename Sum.inr (P i j))
        (D.e j - weight i) := rename_weighted (w := coneWeights D.w) Sum.inr_injective hh
    simpa only [smul_eq_mul,mul_one,Nat.add_sub_of_le hl] using
      (((hs.pow (weight i)).C_mul (t i)).mul ht)
  · rw [hz,map_zero,mul_zero]
    exact isWeightedHomogeneous_zero _ _ _

/-- Putting the transverse variable equal to zero gives the original relation. -/
theorem equations_specialize (P : ParameterIndex d → Fin k → MvPolynomial (Fin r) ℂ)
    (t : Params d) (j : Fin k) :
    specializeNormal r (weightedDeformationEquations weight D.R P t j) = D.R j := by
  unfold weightedDeformationEquations specializeNormal
  rw [map_add,map_sum,aeval_rename]
  have he : (Sum.elim (fun _ : Unit ↦ (0 : MvPolynomial (Fin r) ℂ)) X) ∘ Sum.inr = X := rfl
  rw [he,aeval_X_left]
  simp [weight]

end FormalNeighborhoods.Deformation
