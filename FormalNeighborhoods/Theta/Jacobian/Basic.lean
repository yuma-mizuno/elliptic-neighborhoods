module

public import FormalNeighborhoods.Theta.Presentation.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import FormalNeighborhoods.Theta.WeightedEvaluation
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The weighted Jacobian of the theta cone

The Jacobian of the relations sends variations of the generators to variations of the equations. Its homogeneous source and target use the theta pieces shifted by the generator and relation weights.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open MvPolynomial

variable {d : Data} {r k : ℕ}

/-- The theta piece in weight `l - m`, with zero space when the weight shift is negative. -/
def ThetaCone.shiftedPiece (d : Data) (m l : ℕ) : Submodule ℂ (ℂ → ℂ) :=
  if m ≤ l then ThetaPiece d (l-m) else ⊥

theorem ThetaCone.generator_mem (D : ThetaCone d r k) (i : Fin r) :
    D.x i ∈ ThetaPiece d (D.w i) := by
  have he := D.presentation.2 (D.w i)
  apply he.le
  exact ⟨X i, isWeightedHomogeneous_X ℂ D.w i, eval₂Hom_X' _ _ _⟩

private theorem shiftedPiece_mul {a b m : ℕ} {u v : ℂ → ℂ}
    (hu : u ∈ ThetaPiece d a) (hv : v ∈ ThetaCone.shiftedPiece d m b) :
    u*v ∈ ThetaCone.shiftedPiece d m (a+b) := by
  by_cases hb : m ≤ b
  · have hab : m ≤ a+b := by omega
    rw [ThetaCone.shiftedPiece, ite_eq_left hb] at hv
    rw [ThetaCone.shiftedPiece, ite_eq_left hab]
    simpa only [ThetaPiece, ← Nat.mul_add, show a+(b-m) = a+b-m by omega, Pi.mul_def, add_zero] using
      TauCeti.mul_mem_thetaSections hu hv
  · have hv' : v = 0 := by simpa [ThetaCone.shiftedPiece, hb] using hv
    rw [hv',mul_zero]
    exact Submodule.zero_mem _

theorem pderiv_eq_zero_of_degree_lt {ι : Type*} {w : ι → ℕ}
    {p : MvPolynomial ι ℂ} {a : ℕ} (h : p.IsWeightedHomogeneous w a) (i : ι)
    (hi : a < w i) : pderiv i p = 0 := by
  classical
  rw [← p.support_sum_monomial_coeff, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hweight := h (mem_support_iff.mp hs)
  have he : s i = 0 := by
    by_contra hn
    have him : i ∈ s.support := Finsupp.mem_support_iff.mpr hn
    rw [Finsupp.weight_apply, Finsupp.sum] at hweight
    simp only [smul_eq_mul] at hweight
    have hle : s i * w i ≤ ∑ j ∈ s.support, s j * w j :=
      Finset.single_le_sum (f := fun j ↦ s j * w j) (fun j (_ : j ∈ s.support) ↦ Nat.zero_le _) him
    have hs' : w i ≤ s i * w i := by
      simpa only [one_mul] using Nat.mul_le_mul_right (w i) (show 1 ≤ s i by omega)
    omega
  simp [pderiv_monomial, he]

/-- Variations of the generators lowering each generator weight by `m`. -/
def ThetaCone.JacobianSource (D : ThetaCone d r k) (m : ℕ) :=
  Submodule.pi Set.univ (fun i ↦ ThetaCone.shiftedPiece d m (D.w i))

/-- Variations of the relations lowering each relation weight by `m`. -/
def ThetaCone.JacobianTarget (D : ThetaCone d r k) (m : ℕ) :=
  Submodule.pi Set.univ (fun j ↦ ThetaCone.shiftedPiece d m (D.e j))

theorem ThetaCone.jacobian_mem (D : ThetaCone d r k) (m : ℕ)
    (v : D.JacobianSource m) (j : Fin k) :
    (∑ i, eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (pderiv i (D.R j)) * v.val i) ∈
      ThetaCone.shiftedPiece d m (D.e j) := by
  apply Submodule.sum_mem
  intro i _
  by_cases hi : D.w i ≤ D.e j
  · have hDeg : D.e j-D.w i + D.w i = D.e j := Nat.sub_add_cancel hi
    have hPoly := (D.homogeneous j).pderiv (i := i) hDeg
    have hv : v.val i ∈ ThetaCone.shiftedPiece d m (D.w i) := v.property i (Set.mem_univ _)
    have hu := evaluate_weighted_homogeneous (⟨d.τ,d.hτ⟩ : UpperHalfPlane) d.n D.w D.x
      D.generator_mem hPoly
    rw [← hDeg]
    exact shiftedPiece_mul hu hv
  · rw [pderiv_eq_zero_of_degree_lt (D.homogeneous j) i (lt_of_not_ge hi), map_zero, zero_mul]
    exact Submodule.zero_mem _

/-- The weighted Jacobian acts on sections of the indicated shifted weights. -/
def ThetaCone.jacobian (D : ThetaCone d r k) (m : ℕ) :
    D.JacobianSource m →ₗ[ℂ] D.JacobianTarget m where
  toFun v := ⟨fun j ↦ ∑ i, eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (pderiv i (D.R j)) * v.val i,
    fun j _ ↦ D.jacobian_mem m v j⟩
  map_add' v u := by
    apply Subtype.ext
    funext j z
    simp only [Finset.sum_apply, Pi.mul_apply, Submodule.coe_add, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' c v := by
    apply Subtype.ext
    funext j z
    simp only [Finset.sum_apply, Pi.mul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The component of the weighted Jacobian at each relation is contraction of the evaluated
polynomial gradient with a generator variation. -/
theorem ThetaCone.jacobian_apply (D : ThetaCone d r k) (m : ℕ)
    (v : D.JacobianSource m) (j : Fin k) :
    (D.jacobian m v).val j = ∑ i, eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (pderiv i (D.R j)) * v.val i :=
  rfl

end FormalNeighborhoods
