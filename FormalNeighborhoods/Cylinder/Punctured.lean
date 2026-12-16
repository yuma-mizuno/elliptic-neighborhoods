module

public import FormalNeighborhoods.Cylinder.Grid
public import Mathlib.Analysis.Complex.Periodic

/-!
# Triviality on the punctured plane

A cocycle on the punctured plane lifts along the exponential map. Local frames of uniform size
on the additive plane give a punctured-plane frame by comparison across logarithm branches.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology
variable {ι : Type*}


open Function.Periodic

/-- The width-one exponential from the additive covering plane to the punctured plane. -/
abbrev q := qParam 1

/-- An open domain in the punctured plane obtained by imposing one of the two logarithmic cuts. -/
def cut : Bool → Set ℂ
  | false => Complex.slitPlane
  | true => (fun z ↦ -z) ⁻¹' Complex.slitPlane

/-- The logarithm branch on the specified cut, in the normalization of the width-one exponential. -/
def branch : Bool → ℂ → ℂ
  | false => invQParam 1
  | true => fun z ↦ invQParam 1 (-z) + 1/2

theorem cut_open (i : Bool) : IsOpen (cut i) := by
  cases i
  · exact Complex.isOpen_slitPlane
  · exact Complex.isOpen_slitPlane.preimage continuous_neg

theorem cut_nz (i : Bool) {z : ℂ} (hz : z ∈ cut i) : z ≠ 0 := by
  cases i
  · exact Complex.slitPlane_ne_zero hz
  · exact neg_ne_zero.mp (Complex.slitPlane_ne_zero hz)

theorem branch_hol (i : Bool) {z : ℂ} (hz : z ∈ cut i) :
    DifferentiableAt ℂ (branch i) z := by
  cases i
  · exact differentiableAt_const _ |>.mul (Complex.differentiableAt_log hz)
  · exact (differentiableAt_const _ |>.mul
      ((Complex.differentiableAt_log hz).comp z differentiableAt_id.neg)).add_const _

theorem q_branch (i : Bool) {z : ℂ} (hz : z ∈ cut i) : q (branch i z) = z := by
  cases i
  · exact qParam_right_inv one_ne_zero (cut_nz _ hz)
  · unfold branch q
    have e := qParam_add_half_period (h := 1/2) (by norm_num) (invQParam 1 (-z))
    rw [show (2:ℝ)*(1/2)=1 by norm_num,qParam_right_inv one_ne_zero
      (Complex.slitPlane_ne_zero hz),neg_neg,add_comm] at e
    simpa using e

namespace Cocycle
variable {C : Cocycle ι}

theorem logs_off_real : HasLogs {z : ℂ | z.im ≠ 0} := by
  intro r hr hn
  let L : Set ℂ := {z | z.im < 0}
  let H : Set ℂ := {z | 0 < z.im}
  have hl : IsOpen L := isOpen_lt Complex.continuous_im continuous_const
  have hh : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨a,ha,ea⟩ := logs_of_convex hl (convex_halfSpace_lt Complex.imLm.isLinear 0) r
    (hr.mono (fun _ hz ↦ LT.lt.ne hz)) (fun z hz ↦ hn z (LT.lt.ne hz))
  obtain ⟨b,hb,eb⟩ := logs_of_convex hh (convex_halfSpace_gt Complex.imLm.isLinear 0) r
    (hr.mono (fun _ hz ↦ LT.lt.ne' hz)) (fun z hz ↦ hn z (LT.lt.ne' hz))
  refine ⟨fun z ↦ if z.im < 0 then a z else b z,?_,?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    rcases lt_or_gt_of_ne hz with h|h
    · apply (ha.differentiableAt (hl.mem_nhds h)).congr_of_eventuallyEq
      filter_upwards [hl.mem_nhds h] with y hy
      simp [show y.im < 0 from hy]
    · apply (hb.differentiableAt (hh.mem_nhds h)).congr_of_eventuallyEq
      filter_upwards [hh.mem_nhds h] with y hy
      simp [not_lt.mpr (le_of_lt (show 0 < y.im from hy))]
  · intro z hz
    rcases lt_or_gt_of_ne hz with h|h
    · simp [h,ea z h]
    · simp [h.not_gt,eb z h]

theorem cut_logs (i j : Bool) (h : i ≠ j) : HasLogs (cut i ∩ cut j) := by
  have he : cut false ∩ cut true = {z : ℂ | z.im ≠ 0} := by
    ext z
    simp only [cut,mem_inter_iff,mem_preimage,Complex.mem_slitPlane_iff,
      Complex.neg_re,Complex.neg_im,neg_ne_zero,mem_ofPred_eq]
    constructor
    · rintro ⟨a|a,b|b⟩ <;> first | assumption | linarith
    · exact fun hz ↦ ⟨Or.inr hz,Or.inr hz⟩
  cases i <;> cases j <;> first | contradiction | rw [he]; exact logs_off_real | rw [inter_comm,he]; exact logs_off_real

/-- The cocycle pulled back to the additive plane along the exponential map. -/
def pull (C : Cocycle ι) : Cocycle ι where
  U i := q ⁻¹' C.U i
  isOpen i := (C.isOpen i).preimage continuous_qParam
  c i j := C.c i j ∘ q
  hol i j z hi hj := (C.hol i j _ hi hj).comp z (differentiable_qParam _)
  nz i j z := C.nz i j (q z)
  comp i j k z := C.comp i j k (q z)

theorem cut_trivial (h : C.pull.TrivialOn univ) (i : Bool) : C.TrivialOn (cut i) := by
  obtain ⟨b⟩ := h
  have he k z (hz : z ∈ cut i) (hk : z ∈ C.U k) : branch i z ∈ C.pull.U k :=
    show q (branch i z) ∈ C.U k by rwa [q_branch i hz]
  refine ⟨⟨fun k ↦ b.b k ∘ branch i,fun k z hz hk ↦
    (b.hol _ _ trivial (he k z hz hk)).comp _ (branch_hol _ hz),
    fun k z hz hk ↦ b.nz _ _ trivial (he k z hz hk),?_⟩⟩
  intro k j z hz hk hj
  have e := b.rel k j _ trivial (he k z hz hk) (he j z hz hj)
  change C.c k j (q (branch i z)) * _ = _ at e
  rw [q_branch i hz] at e
  exact e

/-- A cocycle covering the punctured plane has a global frame if its exponential pullback has frames
on every ball of the stated radius. -/
theorem punctured {r : ℝ} (hr : 0 < r)
    (hcov : ∀ z : ℂ, z ≠ 0 → ∃ k, z ∈ C.U k)
    (h : ∀ z, C.pull.TrivialOn (Metric.ball z (3*r))) :
    C.TrivialOn {z | z ≠ 0} := by
  have h0 := grid hr (C := C.pull) (fun z ↦ hcov _ (qParam_ne_zero z)) h
  apply (chain cut_open (cut_trivial h0) (fun i z hz ↦ hcov z (cut_nz i hz))
    cut_logs (by intro i j k; cases i <;> cases j <;> cases k <;> simp)).mono
  intro z hz
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz with h|h
  · exact mem_iUnion.mpr ⟨false,h⟩
  · exact mem_iUnion.mpr ⟨true,h⟩

end Cocycle
end FormalNeighborhoods.CylinderCover
