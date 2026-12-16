module

public import FormalNeighborhoods.Formal.Series
public import FormalNeighborhoods.Theta.Cubic.Geometry
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Basic

/-! # The transverse formal parameter of a smooth plane cubic -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CubicPresentation

open PowerSeries MvPolynomial

/-- Entire, 1-periodic functions are the coefficients of a formal chart on the cylinder. -/
def cylinderFunctions : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ Function.Periodic f 1}
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1, fun z ↦ by
    simp only [Pi.add_apply, hf.2 z, hg.2 z]⟩
  mul_mem' := fun hf hg ↦ ⟨hf.1.mul hg.1, fun z ↦ by
    simp only [Pi.mul_apply, hf.2 z, hg.2 z]⟩
  algebraMap_mem' := fun c ↦
    ⟨(differentiable_const c : Differentiable ℂ (fun _ : ℂ ↦ c)), fun _ ↦ rfl⟩

/-- The type of entire functions on the complex plane with period one. -/
abbrev CylinderFunctions := ↥cylinderFunctions

/-- The three cubic theta coordinates on the cylinder before introducing a transverse variable. -/
def cylinderBoundary (τ : UpperHalfPlane) (i : Fin 3) : CylinderFunctions := by
  refine ⟨coordinates τ i, (TauCeti.mem_thetaSections_iff.mp (sectionAt τ i).property).1, ?_⟩
  intro z
  simpa [coordinates] using (TauCeti.mem_thetaSections_iff.mp (sectionAt τ i).property).2.1 z

private theorem coeff_zero_aeval {ι R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : ι → PowerSeries S) (p : MvPolynomial ι R) :
    coeff 0 (aeval x p) = aeval (fun i ↦ coeff 0 (x i)) p := by
  simp only [coeff_zero_eq_constantCoeff_apply, ← PowerSeries.constantCoeffAlgHom_apply (A := R),
    ← AlgHom.comp_apply]
  congr 1
  apply algHom_ext
  simp

/-- The order-one coefficient is the directional derivative at the boundary point. -/
theorem coeff_one_aeval_affine {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S] [Algebra R S]
    (x a : ι → S) (p : MvPolynomial ι R) :
    coeff 1 (aeval (fun i ↦ PowerSeries.C (x i) + PowerSeries.C (a i) * PowerSeries.X) p)
      = ∑ i, a i * aeval x (pderiv i p) := by
  classical
  let L : ι → PowerSeries S := fun i ↦ PowerSeries.C (x i) + PowerSeries.C (a i) * PowerSeries.X
  change coeff 1 (aeval L p) = _
  have h0 (p : MvPolynomial ι R) : coeff 0 (aeval L p) = aeval x p := by
    rw [coeff_zero_aeval]
    congr 2
    funext j
    simp [L]
  induction p using MvPolynomial.induction_on with
  | C r => simp [PowerSeries.algebraMap_apply]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, mul_add]
  | mul_X p i hp =>
    rw [map_mul, coeff_one_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, h0, h0, hp]
    have h1 : coeff 1 (L i) = a i := by
      simp [L, PowerSeries.coeff_C]
    simp only [aeval_X, h1, pderiv_mul, map_add, map_mul, pderiv_X, Pi.single_apply, mul_add,
      Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    have hs : ∑ j, a j * aeval x p * aeval x (if i = j then 1 else (0 : MvPolynomial ι R)) = a i * aeval x p := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
      simp
    rw [hs]

private theorem boundary_equation (τ : UpperHalfPlane) : aeval (cylinderBoundary τ) (equation τ) = 0 := by
  apply Subtype.ext
  change cylinderFunctions.val (aeval (cylinderBoundary τ) (equation τ)) = 0
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  exact evaluate_equation τ

/-- A holomorphic transverse direction on the periodic cylinder. -/
structure TransverseField (τ : UpperHalfPlane) where
  coeffs : Fin 3 → CylinderFunctions
  normalized :
    ∑ i, coeffs i * aeval (cylinderBoundary τ) (pderiv i (equation τ)) = 1

/-- The cubic equation evaluated along the line through the boundary theta point in the prescribed
transverse direction. -/
def lineEvaluation (τ : UpperHalfPlane) (ν : TransverseField τ) : PowerSeries CylinderFunctions :=
  aeval (fun i ↦ PowerSeries.C (cylinderBoundary τ i) + PowerSeries.C (ν.coeffs i) * PowerSeries.X) (equation τ)

private theorem lineEvaluation_zero (τ : UpperHalfPlane) (ν : TransverseField τ) :
    (lineEvaluation τ ν).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, lineEvaluation, coeff_zero_aeval]
  simpa using boundary_equation τ

private theorem lineEvaluation_one (τ : UpperHalfPlane) (ν : TransverseField τ) :
    coeff 1 (lineEvaluation τ ν) = 1 := by
  rw [lineEvaluation, coeff_one_aeval_affine]
  exact ν.normalized

/-- The compositional inverse of the normal parameter obtained by evaluating the cubic along the
transverse line. -/
def lineInverse (τ : UpperHalfPlane) (ν : TransverseField τ) :
    PowerSeries CylinderFunctions :=
  (lineEvaluation τ ν).substInvOfIsUnit (by rw [lineEvaluation_one]; exact isUnit_one)

private theorem lineInverse_hasSubst (τ : UpperHalfPlane) (ν : TransverseField τ) :
    HasSubst (lineInverse τ ν) :=
  HasSubst.substInvOfIsUnit _ _

/-- The cubic coordinates as series in the normal variable whose value is the cubic equation. -/
def cylinderCoordinates (τ : UpperHalfPlane) (ν : TransverseField τ) (i : Fin 3) :
    PowerSeries CylinderFunctions :=
  PowerSeries.C (cylinderBoundary τ i) + PowerSeries.C (ν.coeffs i) * lineInverse τ ν

private theorem cylinderCoordinates_equation (τ : UpperHalfPlane) (ν : TransverseField τ) :
    aeval (cylinderCoordinates τ ν) (equation τ) = PowerSeries.X := by
  have he := PowerSeries.subst_substInvOfIsUnit_right (lineEvaluation τ ν)
    (lineEvaluation_zero τ ν) (by rw [lineEvaluation_one]; exact isUnit_one)
  change (lineEvaluation τ ν).subst (lineInverse τ ν) = PowerSeries.X at he
  rw [← he]
  let φ : PowerSeries CylinderFunctions →ₐ[ℂ] PowerSeries CylinderFunctions :=
    (PowerSeries.substAlgHom (R := CylinderFunctions) (lineInverse_hasSubst τ ν)).restrictScalars ℂ
  have hφ (q : PowerSeries CylinderFunctions) : φ q = q.subst (lineInverse τ ν) := by
    change (PowerSeries.substAlgHom (R := CylinderFunctions) (lineInverse_hasSubst τ ν)) q = _
    rw [PowerSeries.coe_substAlgHom]
  rw [← hφ]
  unfold lineEvaluation
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  simp only [cylinderCoordinates, hφ, PowerSeries.subst_add (lineInverse_hasSubst τ ν),
    PowerSeries.subst_mul (lineInverse_hasSubst τ ν), PowerSeries.subst_C, PowerSeries.subst_X (lineInverse_hasSubst τ ν)]
  rfl

/-- Reparametrize the affine line in direction ν by the cubic equation. -/
def formalCoordinates (τ : UpperHalfPlane) (ν : TransverseField τ) (i : Fin 3) : Series :=
  PowerSeries.map cylinderFunctions.val.toRingHom (cylinderCoordinates τ ν i)

theorem formalCoordinates_entire (τ : UpperHalfPlane) (ν : TransverseField τ) (i : Fin 3) :
    Entire (formalCoordinates τ ν i) := by
  intro j z
  rw [formalCoordinates, PowerSeries.coeff_map]
  exact ((coeff j (cylinderCoordinates τ ν i)).property.1).analyticAt z

theorem formalCoordinates_periodic (τ : UpperHalfPlane) (ν : TransverseField τ) (i : Fin 3) :
    PeriodicSeries (formalCoordinates τ ν i) := by
  intro j
  rw [formalCoordinates, PowerSeries.coeff_map]
  exact (coeff j (cylinderCoordinates τ ν i)).property.2

theorem formalCoordinates_boundary (τ : UpperHalfPlane) (ν : TransverseField τ) (i : Fin 3) :
    coeff 0 (formalCoordinates τ ν i) = coordinates τ i := by
  rw [formalCoordinates, PowerSeries.coeff_map]
  simp [cylinderCoordinates, lineInverse, coeff_zero_eq_constantCoeff_apply]
  rfl

theorem formalCoordinates_equation (τ : UpperHalfPlane) (ν : TransverseField τ) :
    aeval (formalCoordinates τ ν) (equation τ) = PowerSeries.X := by
  let φ := PowerSeries.mapAlgHom cylinderFunctions.val
  have h := congrArg φ (cylinderCoordinates_equation τ ν)
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h
  have hg (i : Fin 3) : φ (cylinderCoordinates τ ν i) = formalCoordinates τ ν i := by
    dsimp only [φ, formalCoordinates]
    rw [PowerSeries.mapAlgHom_apply]
    rfl
  simp_rw [hg] at h
  simpa only [φ, PowerSeries.mapAlgHom_apply, PowerSeries.map_X] using h


theorem formalCoordinates_first (τ : UpperHalfPlane) (ν : TransverseField τ) (i : Fin 3) :
    coeff 1 (formalCoordinates τ ν i) = (ν.coeffs i).val := by
  have ha : coeff 1 (lineInverse τ ν) = 1 := by
    let hU : IsUnit (coeff 1 (lineEvaluation τ ν)) := by rw [lineEvaluation_one]; exact isUnit_one
    have hu : hU.unit = 1 := Units.ext ((IsUnit.unit_spec hU).trans (lineEvaluation_one τ ν))
    change coeff 1 ((lineEvaluation τ ν).substInvOfIsUnit hU) = 1
    rw [coeff_one_substInvOfIsUnit, hu]
    rfl
  rw [formalCoordinates, PowerSeries.coeff_map, cylinderCoordinates, map_add, PowerSeries.coeff_C_mul, ha]
  simp

end FormalNeighborhoods.CubicPresentation