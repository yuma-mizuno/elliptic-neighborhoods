module

public import FormalNeighborhoods.Deformation.Equations
public import FormalNeighborhoods.Polar.Scale

/-!
# Dilation of equations for the pole filtration

Rescaling the transverse variable commutes with polynomial evaluation. The resulting formula identifies the rescaled equations with the parameter dilation dictated by their weights.
-/

public section
noncomputable section
namespace FormalNeighborhoods.Deformation
open MvPolynomial
variable {d : Data} {μ : ℝ} {m n : ℕ} {r k : ℕ}

variable (c : ℂ)

theorem eval_equations (D : ThetaCone d r k)
    (P : ParameterIndex d → Fin k → MvPolynomial (Fin r) ℂ)
    (t : Params d) (L : Fin r → Series) (j : Fin k) :
    poleNumeratorEval L (weightedDeformationEquations weight D.R P t j) =
      aeval L (D.R j) + ∑ i, algebraMap ℂ Series (t i) * PowerSeries.X ^ weight i *
        aeval L (P i j) := by
  change aeval (Sum.elim (fun _ ↦ PowerSeries.X) L)
    (weightedDeformationEquations weight D.R P t j) = _
  simp only [weightedDeformationEquations,map_add,map_sum,map_mul,map_pow,
    aeval_C,aeval_X,aeval_rename]
  rfl

theorem dilate_equations (D : ThetaCone d r k)
    (P : ParameterIndex d → Fin k → MvPolynomial (Fin r) ℂ)
    (t : Params d) (L : Fin r → Series) (j : Fin k) :
    dilate c (poleNumeratorEval L (weightedDeformationEquations weight D.R P t j)) =
      poleNumeratorEval (fun i ↦ dilate c (L i))
        (weightedDeformationEquations weight D.R P (fun i ↦ c^weight i * t i) j) := by
  rw [eval_equations,eval_equations,map_add,comp_aeval_apply,map_sum]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_mul, map_pow, AlgHom.commutes, comp_aeval_apply, dilate_X, mul_pow,
    map_mul, map_pow]
  ring

end FormalNeighborhoods.Deformation
