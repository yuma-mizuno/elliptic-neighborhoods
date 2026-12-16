module

public import FormalNeighborhoods.Naturality.Marking.Defs

/-! The affine base map and inverse of a marking. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods.Marking

variable {d d' : Data}

/-- The affine map on the base associated with the marking. -/
def point (A : Marking d d') (z : ℂ) : ℂ := A.α * z + A.t

/-- The inverse affine map on the base associated with the marking. -/
def unpoint (A : Marking d d') (w : ℂ) : ℂ := A.α⁻¹ * w + -(A.α⁻¹ * A.t)

@[simp] theorem unmark_point (A : Marking d d') (z : ℂ) :
    unpoint A (point A z) = z := by
  unfold point unpoint
  field_simp [A.scale]
  ring

@[simp] theorem mark_unpoint (A : Marking d d') (w : ℂ) :
    point A (unpoint A w) = w := by
  unfold point unpoint
  field_simp [A.scale]
  ring

theorem unpoint_shift (A : Marking d d') (l : ℤ × ℤ) (w : ℂ) :
    unpoint A (d'.shift l w) = d.shift (A.L.symm l) (unpoint A w) := by
  apply Function.LeftInverse.injective (unmark_point A)
  have h := A.base (A.L.symm l) (unpoint A w)
  change point A (d.shift (A.L.symm l) (unpoint A w)) =
    d'.shift (A.L (A.L.symm l)) (point A (unpoint A w)) at h
  simpa only [mark_unpoint, AddEquiv.apply_symm_apply] using h.symm

theorem marking_factor (A : Marking d d') (l : ℤ × ℤ) (z : ℂ) :
    (A.r (d.shift l z))⁻¹ * d'.factor (A.L l) (point A z) =
      d.factor l z * (A.r z)⁻¹ := by
  have h := A.normal l z
  change A.r (d.shift l z) * d.factor l z = d'.factor (A.L l) (point A z) * A.r z at h
  field_simp [A.unit]
  linear_combination -h

/-- The inverse marking with the inverse affine base map, inverse normal multiplier, and inverse
lattice map. -/
def reverse (A : Marking d d') : Marking d' d where
  degree := A.degree.symm
  α := A.α⁻¹
  t := -(A.α⁻¹ * A.t)
  r := fun w ↦ (A.r (unpoint A w))⁻¹
  L := A.L.symm
  scale := inv_ne_zero A.scale
  regular := (A.regular.comp (by unfold unpoint; fun_prop)).inv (fun w ↦ A.unit _)
  unit := fun w ↦ inv_ne_zero (A.unit _)
  base := unpoint_shift A
  normal := fun l w ↦ by
    change (A.r (unpoint A (d'.shift l w)))⁻¹ * d'.factor l w =
      d.factor (A.L.symm l) (unpoint A w) * (A.r (unpoint A w))⁻¹
    rw [unpoint_shift]
    simpa only [AddEquiv.apply_symm_apply, mark_unpoint] using
      marking_factor A (A.L.symm l) (unpoint A w)

end FormalNeighborhoods.Marking
