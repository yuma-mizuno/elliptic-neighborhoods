module

public import FormalNeighborhoods.Naturality.Kernel.Inverse

/-! Pullback under a base map and a fibrewise linear multiplier. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}


/-- Pull back a series by a map of the base and a fibrewise linear multiplier of the transverse
variable. -/
def linearPull (f r : ℂ → ℂ) : Series →+* Series :=
  let baseMap := RingHom.pi fun z ↦ Pi.evalRingHom (fun _ : ℂ ↦ ℂ) (f z)
  let pullback := (PowerSeries.rescale r).comp (PowerSeries.map baseMap)
  pullback.copy (fun F ↦ PowerSeries.mk fun i z ↦ r z ^ i * coeff i F (f z)) (by
    funext F
    ext i z
    simp [pullback, baseMap, PowerSeries.coeff_map, Pi.mul_apply, Pi.pow_apply])

theorem coeff_linearPull (f r : ℂ → ℂ) (F : Series) (i : ℕ) (z : ℂ) :
    coeff i (linearPull f r F) z = r z ^ i * coeff i F (f z) := by
  change coeff i (PowerSeries.mk fun i z ↦ r z ^ i * coeff i F (f z)) z = _
  rw [coeff_mk]

theorem linearPull_euler (f r : ℂ → ℂ) (F : Series) :
    linearPull f r (euler F) = euler (linearPull f r F) := by
  ext i z
  simp only [coeff_linearPull,coeff_euler,Pi.mul_apply,Pi.natCast_apply]
  ring

theorem linearPull_C (f r g : ℂ → ℂ) :
    linearPull f r (C g) = C (g ∘ f) := by
  ext i z
  cases i <;> simp [coeff_linearPull]

theorem linearPull_X (f r : ℂ → ℂ) : linearPull f r X = X * C r := by
  ext i z
  cases i with
  | zero => simp [coeff_linearPull]
  | succ i =>
    rw [coeff_linearPull,coeff_succ_X_mul]
    cases i <;> simp [coeff_X]

theorem linearPull_pull (f r : ℂ → ℂ) (Z V F : Series) :
    linearPull f r (pull Z V F) = pull (linearPull f r Z) (linearPull f r V) F := by
  have he : coeff 0 (linearPull f r Z) = coeff 0 Z ∘ f := by
    funext z
    simp [coeff_linearPull]
  ext i z
  rw [coeff_linearPull]
  simp only [pull, coeff_mk, he, Function.comp_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [← linearPull_C, ← map_sub, ← map_pow, ← map_pow, ← map_mul, coeff_linearPull]
  ring

theorem linearPull_eq_pull (f r : ℂ → ℂ) (F : Series) :
    linearPull f r F = pull (C f) (X * C r) F := by
  have e : pull Series.base X F = F := by
    ext i z
    rw [Series.base,coeff_pull_C, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
    · simp
    intro j _ hj
    simp [coeff_X_pow, Ne.symm hj]
  have h := linearPull_pull f r Series.base X F
  rw [e,Series.base,linearPull_C,Function.id_comp,linearPull_X] at h
  exact h

theorem deckPull_pull (d : Data) (l : ℤ × ℤ) (Z V F : Series) :
    deckPull d l (pull Z V F) = pull (deckPull d l Z) (deckPull d l V) F :=
  linearPull_pull (d.shift l) (d.factor l) _ _ _

namespace Marking

variable (A : Marking d d')

/-- The pullback of formal series under a marking, using its affine base map and normal
multiplier. -/
def transport : Series →+* Series := linearPull A.point A.r

theorem coeff_transport (F : Series) (i : ℕ) (z : ℂ) :
    coeff i (A.transport F) z = A.r z ^ i * coeff i F (A.point z) :=
  coeff_linearPull _ _ _ _ _

theorem deck_transport (l : ℤ × ℤ) (F : Series) :
    deckPull d l (A.transport F) = A.transport (deckPull d' (A.L l) F) := by
  ext i z
  simp only [deckPull,coeff_mk,coeff_transport,point,A.base,← mul_assoc,← mul_pow]
  rw [mul_comm (d.factor l z),A.normal,mul_comm (A.r z)]

theorem smooth_transport {F : Series} (eF : SmoothCoeffs F) : SmoothCoeffs (A.transport F) := by
  have hr : ContDiff ℝ ∞ A.r :=
    (A.regular.contDiff : ContDiff ℂ ∞ A.r).restrict_scalars ℝ
  have hp : ContDiff ℝ ∞ A.point := by unfold point; fun_prop
  intro j
  rw [show coeff j (A.transport F) = fun z ↦ A.r z ^ j * coeff j F (A.point z) from
    funext (A.coeff_transport _ _)]
  exact (hr.pow _).mul ((eF j).comp hp)

end Marking
end FormalNeighborhoods
