module

public import FormalNeighborhoods.Cylinder.Chain

/-!
# Cocycle trivializations over a strip cover

Uniformly local holomorphic frames on the plane give a global frame. Overlapping strips give the
ordered open covers whose overlaps support the required logarithms.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology
variable {ι : Type*}

namespace Cocycle
variable {C : Cocycle ι}

/-- A strip slightly wider than a grid cell. -/
def strip (f : ℂ →L[ℝ] ℝ) (r : ℝ) (i : ℤ) : Set ℂ :=
  f ⁻¹' Ioo ((i - 1/4) * r) ((i + 5/4) * r)

variable (f : ℂ →L[ℝ] ℝ) {r : ℝ}

theorem strip_open (r : ℝ) (i : ℤ) : IsOpen (strip f r i) :=
  isOpen_Ioo.preimage f.continuous

theorem strip_convex (r : ℝ) (i : ℤ) : Convex ℝ (strip f r i) :=
  (convex_Ioo _ _).linear_preimage f.toLinearMap

theorem strip_cover (hr : 0 < r) (z : ℂ) : ∃ i, z ∈ strip f r i := by
  refine ⟨⌊f z / r⌋,?_,?_⟩
  · exact (lt_div_iff₀ hr).mp (by linarith [Int.floor_le (f z / r)])
  · exact (div_lt_iff₀ hr).mp (by linarith [Int.lt_floor_add_one (f z / r)])

theorem strip_near (hr : 0 < r) {i j : ℤ} {z : ℂ} (hi : z ∈ strip f r i)
    (hj : z ∈ strip f r j) : i ≤ j + 1 := by
  have h : (i : ℝ) - 1/4 < j + 5/4 := (mul_lt_mul_iff_left₀ hr).mp (hi.1.trans hj.2)
  have he : i < j+2 := by exact_mod_cast (show (i:ℝ) < j+2 by linarith)
  omega

/-- A frame on each intersection of a convex open set with a grid strip gives a frame on the convex
open set. -/
theorem strip_chain (hr : 0 < r) {V : Set ℂ} (hv : IsOpen V) (hc : Convex ℝ V)
    (hcov : ∀ z, ∃ k, z ∈ C.U k) (h : ∀ i, C.TrivialOn (V ∩ strip f r i)) :
    C.TrivialOn V := by
  have ho i := hv.inter (strip_open f r i)
  apply (chain ho h (fun _ z _ ↦ hcov z) ?_ ?_).mono
  · intro z hz
    obtain ⟨i,hi⟩ := strip_cover f hr z
    exact mem_iUnion.mpr ⟨i,hz,hi⟩
  · intro i j _
    exact logs_of_convex ((ho i).inter (ho j))
      ((hc.inter (strip_convex f r i)).inter (hc.inter (strip_convex f r j)))
  · rintro i j k z ⟨⟨⟨_,hi⟩,⟨_,hj⟩⟩,⟨_,hk⟩⟩
    have e₁ := strip_near f hr hi hj
    have e₂ := strip_near f hr hj hi
    have e₃ := strip_near f hr hi hk
    have e₄ := strip_near f hr hk hi
    have e₅ := strip_near f hr hj hk
    have e₆ := strip_near f hr hk hj
    omega

/-- A cocycle on the plane with frames on all balls of one fixed positive radius has a global
holomorphic frame. -/
theorem grid (hr : 0 < r) (hcov : ∀ z, ∃ k, z ∈ C.U k)
    (h : ∀ z, C.TrivialOn (Metric.ball z (3*r))) :
    C.TrivialOn univ := by
  apply strip_chain Complex.reCLM hr isOpen_univ convex_univ hcov
  intro i
  rw [univ_inter]
  apply strip_chain Complex.imCLM hr (strip_open _ _ _) (strip_convex _ _ _) hcov
  intro j
  let z : ℂ := ↑((i : ℝ)*r) + ↑((j : ℝ)*r) * Complex.I
  apply (h z).mono
  rintro w ⟨hi,hj⟩
  rw [Metric.mem_ball,dist_eq_norm]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  have h₁ : |(w-z).re| < 3*r/2 := by
    change (i-1/4)*r < w.re ∧ w.re < (i+5/4)*r at hi
    simp only [z,Complex.sub_re,Complex.add_re,Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero,abs_lt]
    constructor <;> linarith
  have h₂ : |(w-z).im| < 3*r/2 := by
    change (j-1/4)*r < w.im ∧ w.im < (j+5/4)*r at hj
    simp only [z,Complex.sub_im,Complex.add_im,Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re,zero_add,abs_lt]
    constructor <;> linarith
  linarith

end Cocycle
end FormalNeighborhoods.CylinderCover
