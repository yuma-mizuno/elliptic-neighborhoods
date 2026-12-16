module

public import FormalNeighborhoods.Theta.Pullback

/-! A lattice isomorphism carries the oriented area of one period
parallelogram to that of the other. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}


namespace Marking

variable (A : Marking d d')

theorem periods (l : ℤ × ℤ) :
    A.α * (l.1 + l.2 * d.τ : ℂ) = ((A.L l).1 + (A.L l).2 * d'.τ : ℂ) := by
  have e := A.base l 0
  simp only [Data.shift, zero_add,mul_zero] at e
  linear_combination e

private def oriented (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

private def det (l k : ℤ × ℤ) : ℤ := l.1 * k.2 - l.2 * k.1

private theorem oriented_periods (τ : ℂ) (l k : ℤ × ℤ) :
    oriented (l.1 + l.2 * τ) (k.1 + k.2 * τ) = det l k * τ.im := by
  simp [oriented,det]
  ring

private theorem det_relation (l k : ℤ × ℤ) :
    Complex.normSq A.α * (det l k * d.τ.im) = det (A.L l) (A.L k) * d'.τ.im := by
  rw [← oriented_periods, ← oriented_periods, ← A.periods, ← A.periods]
  simp only [oriented,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

theorem area : Complex.normSq A.α * d.τ.im = d'.τ.im := by
  let a : ℤ × ℤ := (1,0)
  let b : ℤ × ℤ := (0,1)
  have he : det a b = 1 := by simp [a,b,det]
  have h₁ := A.det_relation a b
  have h₂ := A.det_relation (A.L.symm a) (A.L.symm b)
  rw [he, Int.cast_one,one_mul] at h₁
  rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,he, Int.cast_one,one_mul,
    mul_left_comm] at h₂
  have h : 0 < Complex.normSq A.α * d.τ.im := mul_pos
    (Complex.normSq_pos.mpr A.scale) d.hτ
  have aux {x y : ℝ} {a : ℤ} (e : x = a * y) (hx : 0 < x) (hy : 0 < y) : y ≤ x := by
    have ha : (0 : ℝ) < a := pos_of_mul_pos_left (e ▸ hx) hy.le
    have hi : 0 < a := by exact_mod_cast ha
    rw [e]
    exact le_mul_of_one_le_left hy.le (by exact_mod_cast (show 1 ≤ a by omega))
  exact le_antisymm (aux h₂.symm d'.hτ h) (aux h₁ h d'.hτ)

theorem area_complex :
    A.α * conj A.α * (d.τ.im : ℂ) = (d'.τ.im : ℂ) := by
  rw [Complex.mul_conj,← Complex.ofReal_mul,A.area]

end Marking
end FormalNeighborhoods
