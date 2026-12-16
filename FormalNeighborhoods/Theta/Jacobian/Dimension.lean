module

public import FormalNeighborhoods.Theta.Tangent.Off
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Complex.Theta.Vanishing

/-!
# Dimensions of weighted Jacobian spaces

The dimensions of the source and target are sums of dimensions of shifted theta pieces. Their difference gives the Jacobian cokernel dimension when the Jacobian is injective.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

variable {d : Data} {r k : ℕ}

theorem thetaPiece_finrank (d : Data) (m : ℕ) :
    Module.finrank ℂ (ThetaPiece d m) = if m = 0 then 1 else d.n*m := by
  cases m with
  | zero =>
    simpa [ThetaPiece] using (TauCeti.finrank_thetaSections_zero d.τ d.hτ.ne' 0 0)
  | succ m =>
    simpa only [Nat.succ_ne_zero, ite_false, ThetaPiece] using
      (TauCeti.finrank_thetaSections (Nat.mul_pos d.hn (Nat.zero_lt_succ m)) d.hτ 0 0)

/-- The space of theta sections is finite dimensional, including the constant level. -/
instance thetaPiece_finite (d : Data) (m : ℕ) : Module.Finite ℂ (ThetaPiece d m) :=
  Module.finite_of_finrank_pos (by
    rw [thetaPiece_finrank]
    split_ifs with h
    · exact Nat.zero_lt_one
    · exact Nat.mul_pos d.hn (Nat.pos_of_ne_zero h))

/-- The dimension of the weight-`l` theta piece with shift `m`. -/
def shiftedThetaDimension (n m l : ℕ) : ℕ :=
  if l < m then 0 else if l = m then 1 else n*(l-m)

/-- The dimension of a shifted theta piece is zero at negative weight, one at zero weight, and the
degree of the section otherwise. -/
theorem ThetaCone.shiftedPiece_finrank (d : Data) (m l : ℕ) :
    Module.finrank ℂ (ThetaCone.shiftedPiece d m l) = shiftedThetaDimension d.n m l := by
  by_cases h : l < m
  · have he : ThetaCone.shiftedPiece d m l = ⊥ := ite_eq_right (not_le.mpr h)
    rw [he, shiftedThetaDimension, ite_eq_left h, finrank_bot]
  · have he : ThetaCone.shiftedPiece d m l = ThetaPiece d (l-m) := ite_eq_left (le_of_not_gt h)
    rw [he, shiftedThetaDimension, ite_eq_right h, thetaPiece_finrank]
    by_cases h' : l = m
    · subst l
      simp
    · have h₀ : l-m ≠ 0 := by omega
      simp only [ite_eq_right h', ite_eq_right h₀]

/-- Each shifted theta piece is finite-dimensional, including the zero space at negative weight. -/
instance ThetaCone.shiftedPiece_finite (d : Data) (m l : ℕ) :
    Module.Finite ℂ (ThetaCone.shiftedPiece d m l) := by
  by_cases h : m ≤ l
  · rw [show ThetaCone.shiftedPiece d m l = ThetaPiece d (l-m) from ite_eq_left h]
    infer_instance
  · rw [show ThetaCone.shiftedPiece d m l = ⊥ from ite_eq_right h]
    infer_instance

private def piSubmoduleEquiv {ι : Type*} (P : ι → Submodule ℂ (ℂ → ℂ)) :
    Submodule.pi Set.univ P ≃ₗ[ℂ] ((i : ι) → P i) where
  toFun f i := ⟨f.val i,f.property i (Set.mem_univ _)⟩
  invFun f := ⟨fun i ↦ (f i).val, fun i _ ↦ (f i).property⟩
  left_inv f := by ext i; rfl
  right_inv f := by ext i; rfl
  map_add' f g := by ext i; rfl
  map_smul' c f := by ext i; rfl

/-- The space of fixed-weight generator variations is finite-dimensional. -/
instance ThetaCone.jacobianSource_finite (D : ThetaCone d r k) (m : ℕ) :
    Module.Finite ℂ (D.JacobianSource m) :=
  Module.Finite.of_injective (piSubmoduleEquiv (fun i ↦ shiftedPiece d m (D.w i))).toLinearMap
    (piSubmoduleEquiv (fun i ↦ shiftedPiece d m (D.w i))).injective

/-- The space of fixed-weight relation variations is finite-dimensional. -/
instance ThetaCone.jacobianTarget_finite (D : ThetaCone d r k) (m : ℕ) :
    Module.Finite ℂ (D.JacobianTarget m) :=
  Module.Finite.of_injective (piSubmoduleEquiv (fun j ↦ shiftedPiece d m (D.e j))).toLinearMap
    (piSubmoduleEquiv (fun j ↦ shiftedPiece d m (D.e j))).injective

theorem ThetaCone.jacobianSource_finrank (D : ThetaCone d r k) (m : ℕ) :
    Module.finrank ℂ (D.JacobianSource m) = ∑ i, shiftedThetaDimension d.n m (D.w i) := by
  unfold JacobianSource
  rw [(piSubmoduleEquiv (fun i ↦ shiftedPiece d m (D.w i))).finrank_eq, Module.finrank_pi_fintype]
  simp only [ThetaCone.shiftedPiece_finrank]

theorem ThetaCone.jacobianTarget_finrank (D : ThetaCone d r k) (m : ℕ) :
    Module.finrank ℂ (D.JacobianTarget m) = ∑ j, shiftedThetaDimension d.n m (D.e j) := by
  unfold JacobianTarget
  rw [(piSubmoduleEquiv (fun j ↦ shiftedPiece d m (D.e j))).finrank_eq, Module.finrank_pi_fintype]
  simp only [ThetaCone.shiftedPiece_finrank]

/-- With injectivity available, the dual Jacobian cokernel has the difference of the
dimensions of its target and source. -/
theorem ThetaCone.jacobianCokernel_finrank (D : ThetaCone d r k) {m : ℕ} (hm : 0 < m) :
    Module.finrank ℂ (Module.Dual ℂ (D.JacobianTarget m ⧸ LinearMap.range (D.jacobian m))) =
      (∑ j, shiftedThetaDimension d.n m (D.e j)) - ∑ i, shiftedThetaDimension d.n m (D.w i) := by
  rw [Subspace.dual_finrank_eq]
  have h := (LinearMap.range (D.jacobian m)).finrank_quotient_add_finrank
  rw [← (LinearEquiv.ofInjective _ (D.jacobian_injective m hm)).finrank_eq,
    D.jacobianSource_finrank, D.jacobianTarget_finrank] at h
  omega

theorem ThetaCone.jacobian_cokernel_of_weight_count (D : ThetaCone d r k) (m : ℕ) (hm : 0 < m)
    (hcount : (∑ j, shiftedThetaDimension d.n m (D.e j)) - ∑ i, shiftedThetaDimension d.n m (D.w i) =
      Module.finrank ℂ (PoissonQuotient d m)) :
    let piece := fun l : ℕ ↦ if m ≤ l then ThetaPiece d (l-m) else ⊥
    let B := Submodule.pi Set.univ (fun i ↦ piece (D.w i))
    let T := Submodule.pi Set.univ (fun j ↦ piece (D.e j))
    let ev := MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x
    ∃ J : B →ₗ[ℂ] T,
      (∀ v j, (J v).val j = ∑ i, ev (MvPolynomial.pderiv i (D.R j)) * v.val i) ∧
      Function.Injective J ∧
      Nonempty (Module.Dual ℂ (T ⧸ LinearMap.range J) ≃ₗ[ℂ] PoissonQuotient d m) := by
  refine ⟨D.jacobian m,D.jacobian_apply m,D.jacobian_injective m hm,?_⟩
  change Nonempty (Module.Dual ℂ (D.JacobianTarget m ⧸ LinearMap.range (D.jacobian m)) ≃ₗ[ℂ]
    PoissonQuotient d m)
  exact ⟨LinearEquiv.ofFinrankEq _ _ ((D.jacobianCokernel_finrank hm).trans hcount)⟩

end FormalNeighborhoods
