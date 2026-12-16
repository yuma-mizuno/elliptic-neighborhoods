module

public import FormalNeighborhoods.Deformation.Equations
public import FormalNeighborhoods.Deformation.Scale.Flow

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

theorem dilate_const (a : ℂ) : dilate c (algebraMap ℂ Series a) = algebraMap ℂ Series a := by
  rw [PowerSeries.algebraMap_apply]
  change dilate c (PowerSeries.C (fun _ ↦ a)) = PowerSeries.C (fun _ ↦ a)
  ext m z
  rw [coeff_dilate,PowerSeries.coeff_C]
  split <;> simp_all

theorem dilate_eval {I : Type} (L : I → Series) (p : MvPolynomial I ℂ) :
    dilate c (aeval L p) = aeval (fun i ↦ dilate c (L i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C,aeval_C,dilate_const]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,aeval_X,aeval_X]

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
  rw [eval_equations,eval_equations,map_add,dilate_eval,map_sum]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro i _
  have hx : dilate c PowerSeries.X = algebraMap ℂ Series c * PowerSeries.X :=
    by rw [PowerSeries.algebraMap_apply]; exact PowerSeries.rescale_X (fun _ ↦ c)
  rw [map_mul,map_mul,map_pow,dilate_const,dilate_eval,hx,mul_pow,map_mul,map_pow]
  ring

end FormalNeighborhoods.Deformation
