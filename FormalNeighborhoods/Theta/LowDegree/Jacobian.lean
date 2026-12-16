module

public import FormalNeighborhoods.Theta.Presentation.Comparison
public import FormalNeighborhoods.Theta.Jacobian.Standard
public import FormalNeighborhoods.Theta.LowDegree.Presentations

/-!
# Jacobian cokernels in low degree

For degree at most four, the weighted Jacobian cokernel dimension agrees with the dimension of the Poisson quotient in each positive weight.
-/

public section
noncomputable section

namespace FormalNeighborhoods

variable {d : Data} {r k : ℕ}

/-- The source and target weights of a low-degree theta presentation have the dimension difference
prescribed by the Poisson quotient. -/
theorem ThetaCone.weight_count_of_lowDegree (D : ThetaCone d r k) (hn : d.n ≤ 4)
    {m : ℕ} (hm : 0 < m) :
    (∑ j, shiftedThetaDimension d.n m (D.e j)) - ∑ i, shiftedThetaDimension d.n m (D.w i) =
      Module.finrank ℂ (PoissonQuotient d m) := by
  have compar {r' k' : ℕ} (D₀ : ThetaCone d r' k') (e : ℕ)
      (he : ∀ j, D₀.e j = e) (hInd : LinearIndependent ℂ D₀.R)
      (hc : (∑ j, shiftedThetaDimension d.n m (D₀.e j)) - ∑ i, shiftedThetaDimension d.n m (D₀.w i) =
        Module.finrank ℂ (PoissonQuotient d m)) :
      (∑ j, shiftedThetaDimension d.n m (D.e j)) - ∑ i, shiftedThetaDimension d.n m (D.w i) =
        Module.finrank ℂ (PoissonQuotient d m) := by
    have hh := D.sums_of_weights_eq_of_reference D₀ e he hInd (fun l ↦ ↑(shiftedThetaDimension d.n m l))
    have hh' : (∑ j, shiftedThetaDimension d.n m (D.e j)) + ∑ i, shiftedThetaDimension d.n m (D₀.w i) =
        (∑ i, shiftedThetaDimension d.n m (D.w i)) + ∑ j, shiftedThetaDimension d.n m (D₀.e j) := by
      exact_mod_cast hh
    omega
  by_cases hn' : d.n = 1 ∨ d.n = 2
  · rcases hn' with h | h
    · let D₀ := WeierstrassPresentation.thetaCone d .one h
      exact compar D₀ (D₀.e 0) (WeierstrassPresentation.thetaCone_common_degree d .one h)
        (WeierstrassPresentation.thetaCone_relations_independent d .one h)
        (standard_quotient_weight_count d hm D₀.w D₀.e
          ((WeierstrassPresentation.thetaCone_weights d .one h).imp_right Or.inl))
    · let D₀ := WeierstrassPresentation.thetaCone d .two h
      exact compar D₀ (D₀.e 0) (WeierstrassPresentation.thetaCone_common_degree d .two h)
        (WeierstrassPresentation.thetaCone_relations_independent d .two h)
        (standard_quotient_weight_count d hm D₀.w D₀.e
          ((WeierstrassPresentation.thetaCone_weights d .two h).imp_right Or.inl))
  · have hh : d.n = 3 ∨ d.n = 4 := by have := d.hn; omega
    rcases hh with h | h
    · let D₀ := CubicPresentation.thetaCone d h
      exact compar D₀ 3 (CubicPresentation.thetaCone_common_degree d h)
        (CubicPresentation.thetaCone_relations_independent d h)
        (standard_quotient_weight_count d hm D₀.w D₀.e
          (Or.inr (Or.inr (Or.inl ⟨h,CubicPresentation.thetaCone_weights d h⟩))))
    · let D₀ := QuarticPresentation.thetaCone d h
      exact compar D₀ 2 (QuarticPresentation.thetaCone_common_degree d h)
        (QuarticPresentation.thetaCone_relations_independent d h)
        (standard_quotient_weight_count d hm D₀.w D₀.e
          (Or.inr (Or.inr (Or.inr ⟨h,QuarticPresentation.thetaCone_weights d h⟩))))

theorem ThetaCone.jacobian_cokernel_lowDegree (D : ThetaCone d r k) (hn : d.n ≤ 4) (m : ℕ) (hm : 0 < m) :
    let piece := fun l : ℕ ↦ if m ≤ l then ThetaPiece d (l-m) else ⊥
    let B := Submodule.pi Set.univ (fun i ↦ piece (D.w i))
    let T := Submodule.pi Set.univ (fun j ↦ piece (D.e j))
    let ev := MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x
    ∃ J : B →ₗ[ℂ] T,
      (∀ v j, (J v).val j = ∑ i, ev (MvPolynomial.pderiv i (D.R j)) * v.val i) ∧
      Function.Injective J ∧
      Nonempty (Module.Dual ℂ (T ⧸ LinearMap.range J) ≃ₗ[ℂ] PoissonQuotient d m) :=
  D.jacobian_cokernel_of_weight_count m hm (D.weight_count_of_lowDegree hn hm)

/-- The dual of the positive-weight Jacobian cokernel has the same dimension as the theta bracket
quotient. -/
theorem jacobian_cokernel (D : ThetaCone d r k) (m : ℕ) (hm : 0 < m) :
    let piece := fun l : ℕ ↦ if m ≤ l then ThetaPiece d (l-m) else ⊥
    let B := Submodule.pi Set.univ (fun i ↦ piece (D.w i))
    let T := Submodule.pi Set.univ (fun j ↦ piece (D.e j))
    let ev := MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x
    ∃ J : B →ₗ[ℂ] T,
      (∀ v j, (J v).val j = ∑ i, ev (MvPolynomial.pderiv i (D.R j)) * v.val i) ∧
      Function.Injective J ∧
      Nonempty (Module.Dual ℂ (T ⧸ LinearMap.range J) ≃ₗ[ℂ] PoissonQuotient d m) :=
  D.jacobian_cokernel_lowDegree D.degree_le_four m hm

end FormalNeighborhoods
