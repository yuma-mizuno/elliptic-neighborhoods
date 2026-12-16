module

public import FormalNeighborhoods.Deformation.Input
public import FormalNeighborhoods.Theta.LowDegree.Jacobian

/-!
# Polynomial representatives of the Jacobian quotient

A complement chooses homogeneous relation variations whose classes form a basis of the Jacobian cokernel. These variations supply the terms used to deform the equations.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods.Deformation
open MvPolynomial

variable {d : Data} {r k : ℕ}

/-- The space of relation variations in a given weight modulo variations coming from generator
changes. -/
abbrev RelationQuotient (D : ThetaCone d r k) (m : ℕ) :=
  D.JacobianTarget m ⧸ LinearMap.range (D.jacobian m)

/-- Polynomial representatives of a basis of the weighted Jacobian cokernel for every parameter
weight. -/
structure Complement (D : ThetaCone d r k) where
  P : ParameterIndex d → Fin k → MvPolynomial (Fin r) ℂ
  shape : ∀ i j, (weight i ≤ D.e j ∧
    IsWeightedHomogeneous D.w (P i j) (D.e j - weight i)) ∨ P i j = 0
  vector : (i : ParameterIndex d) → D.JacobianTarget (weight i)
  evaluated : ∀ i j, (vector i).val j = aeval D.x (P i j)
  basis : ∀ j : Fin 6,
    Module.Basis (Fin (Module.finrank ℂ (PoissonQuotient d (j.val+1)))) ℂ
      (RelationQuotient D (j.val+1))
  projected : ∀ (j : Fin 6) i, (LinearMap.range (D.jacobian (j.val+1))).mkQ
    (vector ⟨j,i⟩) = basis j i

private theorem relationQuotient_finrank (D : ThetaCone d r k) (hn : d.n ≤ 4) {m : ℕ}
    (hm : 0 < m) : Module.finrank ℂ (RelationQuotient D m) = Module.finrank ℂ (PoissonQuotient d m) := by
  rw [← Subspace.dual_finrank_eq]
  exact (D.jacobianCokernel_finrank hm).trans (D.weight_count_of_lowDegree hn hm)

/-- Polynomial representatives of a basis of the Jacobian quotient in each parameter weight. -/
theorem exists_complement (D : ThetaCone d r k) (hn : d.n ≤ 4) : Nonempty (Complement D) := by
  classical
  let B (j : Fin 6) := (Module.finBasis ℂ (RelationQuotient D (j.val+1))).reindex
    (finCongr (relationQuotient_finrank D hn (Nat.zero_lt_succ j.val)))
  have hV (i : ParameterIndex d) : ∃ v : D.JacobianTarget (weight i),
      (LinearMap.range (D.jacobian (weight i))).mkQ v = B i.1 i.2 :=
    (LinearMap.range (D.jacobian (weight i))).mkQ_surjective _
  choose V hV using hV
  have hP (i : ParameterIndex d) (j : Fin k) : ∃ P : MvPolynomial (Fin r) ℂ,
      ((weight i ≤ D.e j ∧ IsWeightedHomogeneous D.w P (D.e j - weight i)) ∨ P = 0) ∧
      (V i).val j = aeval D.x P := by
    by_cases h : weight i ≤ D.e j
    · have hJ : (V i).val j ∈ ThetaPiece d (D.e j-weight i) := by
        have he := (V i).property j (Set.mem_univ _)
        change (V i).val j ∈ ThetaCone.shiftedPiece d (weight i) (D.e j) at he
        rwa [ThetaCone.shiftedPiece,ite_eq_left h] at he
      obtain ⟨p,hp,he⟩ := (D.presentation.2 _).ge hJ
      exact ⟨p,Or.inl ⟨h,hp⟩,he.symm⟩
    · have he := (V i).property j (Set.mem_univ _)
      change (V i).val j ∈ ThetaCone.shiftedPiece d (weight i) (D.e j) at he
      rw [ThetaCone.shiftedPiece,ite_eq_right h,Submodule.mem_bot] at he
      exact ⟨0,Or.inr rfl,he.trans (map_zero _).symm⟩
  choose P hP using hP
  exact ⟨⟨P,fun i j ↦ (hP i j).1,V,fun i j ↦ (hP i j).2,B,fun j i ↦ hV ⟨j,i⟩⟩⟩

/-- A linear combination of the chosen quotient representatives lies in the Jacobian range only
when every coefficient is zero. -/
theorem Complement.coord_eq_zero_of_mem_range {D : ThetaCone d r k} (C : Complement D)
    (j : Fin 6) {t : Fin (Module.finrank ℂ (PoissonQuotient d (j.val+1))) → ℂ}
    (ht : ∑ i, t i • C.vector ⟨j,i⟩ ∈ LinearMap.range (D.jacobian (j.val+1))) :
    t = 0 := by
  let Q := (LinearMap.range (D.jacobian (j.val+1))).mkQ
  let v (i : Fin (Module.finrank ℂ (PoissonQuotient d (j.val+1)))) : D.JacobianTarget (j.val+1) :=
    C.vector ⟨j,i⟩
  have he : Q (∑ i, t i • v i) = 0 := by
    apply LinearMap.mem_ker.mp
    change (∑ i, t i • v i) ∈ LinearMap.ker (LinearMap.range (D.jacobian (j.val+1))).mkQ
    rw [Submodule.ker_mkQ]
    exact ht
  simp only [map_sum,map_smul] at he
  have h (i : Fin (Module.finrank ℂ (PoissonQuotient d (j.val+1)))) : Q (v i) = C.basis j i :=
    C.projected j i
  simp only [h] at he
  exact funext (Fintype.linearIndependent_iff.mp (C.basis j).linearIndependent t he)

end FormalNeighborhoods.Deformation
