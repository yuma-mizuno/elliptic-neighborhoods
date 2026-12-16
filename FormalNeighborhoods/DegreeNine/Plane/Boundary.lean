module

public import FormalNeighborhoods.DegreeNine.Plane.Model
public import FormalNeighborhoods.Theta.Cubic.Geometry
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The plane cubic in the Fourier-normalized theta basis -/

@[expose] public section
noncomputable section
namespace DegreeNine

open Matrix MvPolynomial
open FormalNeighborhoods

/-- The degree-three theta sections giving the plane embedding of the elliptic curve at `τ`. -/
abbrev EllipticSections (τ : UpperHalfPlane) := TauCeti.thetaSections 3 τ 0 0

/-- The degree-three theta basis with the Fourier Gaussian normalization used for the plane
coordinates. -/
def planeFourierBasis (τ : UpperHalfPlane) : Module.Basis (Fin 3) ℂ (EllipticSections τ) :=
  (TauCeti.thetaSectionsBasis (by decide : 0 < 3) τ.im_pos 0 0).unitsSMul
    (fun i ↦ Units.mk0 (gaussian τ 3 i.val) (Function.Periodic.qParam_ne_zero _))

private theorem planeFourierBasis_apply (τ : UpperHalfPlane) (i : Fin 3) :
    planeFourierBasis τ i = theta τ τ.im_pos i := by
  simp only [planeFourierBasis, Module.Basis.unitsSMul_apply, Units.smul_def, theta]
  rfl

/-- The degree-three theta basis associated with the Weierstrass presentation of the elliptic curve.
-/
def weierstrassBasis (τ : UpperHalfPlane) :
    Module.Basis (Fin 3) ℂ (EllipticSections τ) :=
  let d : Data := ⟨3, by decide, τ, τ.im_pos⟩
  thetaBasisByOrder d 1 Nat.one_pos

theorem weierstrassBasis_apply (τ : UpperHalfPlane) (i : Fin 3) :
    weierstrassBasis τ i = CubicPresentation.sectionAt τ i := by
  have : FiniteDimensional ℂ (EllipticSections τ) := Module.Finite.of_basis (planeFourierBasis τ)
  unfold weierstrassBasis thetaBasisByOrder
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  fin_cases i <;> simp [poleVector, poleIndex, poleExponentX, poleExponentY, CubicPresentation.sectionAt]

/-- Conversion from the Fourier coordinate vector to the Weierstrass coordinate vector. -/
def planeChange (τ : UpperHalfPlane) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((planeFourierBasis τ).toMatrix (weierstrassBasis τ))ᵀ

theorem planeChange_det_ne_zero (τ : UpperHalfPlane) : (planeChange τ).det ≠ 0 := by
  unfold planeChange
  rw [Matrix.det_transpose]
  have h := congrArg Matrix.det ((planeFourierBasis τ).toMatrix_mul_toMatrix_flip (weierstrassBasis τ))
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

theorem planeChange_mulVec_coordinates (τ : UpperHalfPlane) (z : ℂ) :
    planeChange τ *ᵥ coordinates τ τ.im_pos z = fun i ↦ CubicPresentation.coordinates τ i z := by
  funext i
  have he := (planeFourierBasis τ).sum_toMatrix_smul_self (weierstrassBasis τ) i
  have he' := congrFun (congrArg Subtype.val he) z
  simpa only [planeChange, mulVec, dotProduct, transpose_apply, Submodule.coe_sum, Finset.sum_apply,
    SetLike.val_smul, Pi.smul_apply, smul_eq_mul, planeFourierBasis_apply, coordinates, weierstrassBasis_apply,
    CubicPresentation.coordinates] using he'

/-- The projective cubic in the coordinates used by the degree-nine reconstruction. -/
def planeEquation (τ : UpperHalfPlane) : PlanePolynomial :=
  linearSubst (planeChange τ) (CubicPresentation.equation τ)

theorem planeEquation_cubic (τ : UpperHalfPlane) : (planeEquation τ).IsHomogeneous 3 :=
  (CubicPresentation.equation_homogeneous τ).linearSubst (planeChange τ)

theorem planeEquation_smooth (τ : UpperHalfPlane) (p : Vec 3) (hp : p ≠ 0)
    (he : aeval p (planeEquation τ) = 0) : ∃ i, aeval p (pderiv i (planeEquation τ)) ≠ 0 :=
  exists_aeval_pderiv_linearSubst_ne_zero (planeChange_det_ne_zero τ)
    (CubicPresentation.equation_smooth τ) hp he

theorem planeCoordinates_baseFree (τ : UpperHalfPlane) (z : ℂ) :
    coordinates τ τ.im_pos z ≠ 0 := by
  intro he
  apply CubicPresentation.coordinates_baseFree τ z
  rw [← planeChange_mulVec_coordinates, he, mulVec_zero]

/-- The projective value of the three Fourier-normalized theta sections at the base point `z`. -/
def planeProjectiveCoordinates (τ : UpperHalfPlane) (z : ℂ) : Projectivization ℂ (Vec 3) :=
  Projectivization.mk ℂ (coordinates τ τ.im_pos z) (planeCoordinates_baseFree τ z)

/-- Two plane projective theta coordinates coincide exactly when the two parameters differ by a
lattice period. -/
theorem planeCoordinates_fibers (τ : UpperHalfPlane) (z t : ℂ) :
    planeProjectiveCoordinates τ z = planeProjectiveCoordinates τ t ↔ z-t ∈ τ.periodPair.lattice := by
  rw [← CubicPresentation.projectiveCoordinates_fibers]
  unfold planeProjectiveCoordinates CubicPresentation.projectiveCoordinates
  rw [Projectivization.mk_eq_mk_iff', Projectivization.mk_eq_mk_iff']
  simp_rw [← planeChange_mulVec_coordinates, ← mulVec_smul]
  exact exists_congr (fun _ ↦
    (mulVec_injective_of_det_ne_zero (planeChange_det_ne_zero τ)).eq_iff.symm)

theorem planeCoordinates_range (τ : UpperHalfPlane) :
    Set.range (planeProjectiveCoordinates τ) = TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ planeEquation τ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    apply (TauCeti.complexProjectiveZeroLocus_mk_iff (d := fun _ ↦ 3)
      (fun _ ↦ planeEquation_cubic τ) _ _).mpr
    intro i
    rw [planeEquation, eval_linearSubst, planeChange_mulVec_coordinates, ← CubicPresentation.evaluate_at,
      CubicPresentation.evaluate_equation, Pi.zero_apply]
  · intro P hP
    let x := planeChange τ *ᵥ P.rep
    have hx : x ≠ 0 := by
      intro hx
      exact P.rep_ne_zero (eq_zero_of_mulVec_eq_zero (planeChange_det_ne_zero τ) hx)
    have hcurve : Projectivization.mk ℂ x hx ∈
        TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ CubicPresentation.equation τ) := by
      have he := (TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep (d := fun _ ↦ 3)
        (fun _ ↦ planeEquation_cubic τ) P).mp hP ()
      apply (TauCeti.complexProjectiveZeroLocus_mk_iff (d := fun _ ↦ 3)
        (fun _ ↦ CubicPresentation.equation_homogeneous τ) _ _).mpr
      intro i
      simpa only [planeEquation, eval_linearSubst] using he
    rw [← CubicPresentation.projectiveCoordinates_range] at hcurve
    obtain ⟨z, hz⟩ := hcurve
    refine ⟨z, ?_⟩
    rw [← P.mk_rep]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hz
    refine ⟨c, (mulVec_injective_of_det_ne_zero (planeChange_det_ne_zero τ)) ?_⟩
    rw [mulVec_smul, planeChange_mulVec_coordinates]
    exact hc


/-- Evaluation of a plane polynomial on the three theta sections of the boundary cubic. -/
abbrev planeBoundaryEval (τ : UpperHalfPlane) : PlanePolynomial →ₐ[ℂ] (ℂ → ℂ) :=
  aeval (fun i z ↦ coordinates τ τ.im_pos z i)

private def planeMatrixUnit (τ : UpperHalfPlane) : (Matrix (Fin 3) (Fin 3) ℂ)ˣ :=
  ((Matrix.isUnit_iff_isUnit_det (planeChange τ)).mpr (isUnit_iff_ne_zero.mpr (planeChange_det_ne_zero τ))).unit

private theorem planeMatrixUnit_coe (τ : UpperHalfPlane) : (planeMatrixUnit τ : Matrix _ _ _) = planeChange τ :=
  IsUnit.unit_spec _

theorem planeBoundaryEval_change (τ : UpperHalfPlane) (p : PlanePolynomial) :
    planeBoundaryEval τ (linearSubst (planeChange τ) p) = CubicPresentation.evaluate τ p := by
  rw [aeval_linearSubst, ← aeval_eq_eval₂Hom]
  congr 2
  funext i z
  have he := congrFun (planeChange_mulVec_coordinates τ z) i
  simpa only [mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply, Pi.mul_apply,
    Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] using he

theorem planeBoundaryEval_image (τ : UpperHalfPlane) (m : ℕ) :
    planeBoundaryEval τ '' (homogeneousSubmodule (Fin 3) ℂ m : Set _) =
      (TauCeti.thetaSections (3*m) τ 0 0 : Set _) := by
  have hM : (planeMatrixUnit τ : Matrix _ _ _) = planeChange τ := planeMatrixUnit_coe τ
  let g := linearSubstAlgEquiv (planeMatrixUnit τ)
  have hg (p : PlanePolynomial) : g p = linearSubst (planeChange τ) p := by
    dsimp only [g]
    rw [linearSubstAlgEquiv_apply, hM]
  ext f
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, rfl⟩ := g.surjective p
    have hq : q.IsHomogeneous m := by
      have hh := IsHomogeneous.linearSubst hp ((planeMatrixUnit τ)⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ).val
      rw [← linearSubstAlgEquiv_apply, ← linearSubstAlgEquiv_symm] at hh
      change (g.symm (g q)).IsHomogeneous m at hh
      simpa only [AlgEquiv.symm_apply_apply] using hh
    rw [hg, planeBoundaryEval_change]
    exact CubicPresentation.evaluate_mem_sections τ hq
  · intro hf
    rw [← CubicPresentation.image_homogeneous] at hf
    obtain ⟨q, hq, rfl⟩ := hf
    exact ⟨linearSubst (planeChange τ) q, IsHomogeneous.linearSubst hq _, planeBoundaryEval_change τ q⟩

theorem planeBoundaryEval_kernel (τ : UpperHalfPlane) :
    RingHom.ker (planeBoundaryEval τ).toRingHom = Ideal.span {planeEquation τ} := by
  have hM := planeMatrixUnit_coe τ
  apply le_antisymm
  · intro p hp
    obtain ⟨q, rfl⟩ := linearSubst_surjective (planeMatrixUnit τ) p
    rw [hM] at hp ⊢
    have hq : CubicPresentation.evaluate τ q = 0 := by
      rw [← planeBoundaryEval_change]
      exact hp
    have hq' := RingHom.mem_ker.mpr hq
    rw [CubicPresentation.evaluation_kernel, Ideal.mem_span_singleton] at hq'
    obtain ⟨r, rfl⟩ := hq'
    rw [map_mul, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  · apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    apply RingHom.mem_ker.mpr
    exact (planeBoundaryEval_change τ _).trans (CubicPresentation.evaluate_equation τ)

end DegreeNine
