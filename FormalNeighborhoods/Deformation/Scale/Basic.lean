module

public import FormalNeighborhoods.Deformation.Scale.Equations

/-! Rescaling the transverse variable acts on each deformation parameter by its weight. -/

public section
noncomputable section
namespace FormalNeighborhoods
open MvPolynomial Deformation ThetaCone
variable {d : Data} {μ : ℝ} {r k : ℕ}

/-- A pole presentation transports to the dilated wall when the parameters are scaled by their
weights. -/
theorem PoleReesPresentation.scale {D : ThetaCone d r k}
    {P : ParameterIndex d → Fin k → MvPolynomial (Fin r) ℂ} {h : Walls d} {t : Params d}
    (H : PoleReesPresentation h μ D.w D.x (weightedDeformationEquations weight D.R P t))
    (hP : ∀ i j, (weight i ≤ D.e j ∧
      IsWeightedHomogeneous D.w (P i j) (D.e j - weight i)) ∨ P i j = 0) (c : ℂ) :
    Nonempty (PoleReesPresentation (fun m j ↦ c^m * h m j) μ D.w D.x
      (weightedDeformationEquations weight D.R P (fun i ↦ c^weight i * t i))) := by
  let L := fun i ↦ dilate c (H.lifts i)
  have hl (i : Fin r) : PowerSeries.coeff 0 (L i) = D.x i ∧
      IsPoleNumerator (Walls.scale c h) μ (D.w i) (L i) := by
    refine ⟨?_,dilate_pole c (H.lift_spec i).2⟩
    funext z
    unfold L
    rw [dilate,PowerSeries.coeff_rescale,(H.lift_spec i).1,pow_zero,one_mul]
  let u := fun i ↦ c^weight i * t i
  have he (j : Fin k) : poleNumeratorEval L (weightedDeformationEquations weight D.R P u j) = 0 := by
    refine (dilate_equations c D P t H.lifts j).symm.trans ?_
    have hG := (H.kernel_eq _ _ (equations_homogeneous D hP t j)).mpr
      (Ideal.subset_span (Set.mem_range_self j))
    rw [hG,map_zero]
  exact ⟨⟨L,hl,D.image_eq_of_poleNumerators hl,
    D.kernel_eq_of_equations (fun i ↦ (hl i).1) (equations_homogeneous D hP u)
      (equations_specialize D P u) he⟩⟩

end FormalNeighborhoods
