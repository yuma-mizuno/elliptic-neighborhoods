module

public import FormalNeighborhoods.Naturality.Marking.Transport

/-!
# Theta pullback for lattice translations

A deck marking acts trivially on theta sections through its lattice multiplier. Consequently a wall functional is compatible with its own lattice translates.
-/

public section
noncomputable section

namespace FormalNeighborhoods

namespace Marking

/-- The theta automorphy factor cancels the normal-frame factor of a lattice translation. -/
theorem translation_thetaPullback_apply {d : Data} {l : ℤ × ℤ}
    (R : ThetaPullback (translation d l)) (m : ℕ) (f : ThetaPiece d m) :
    R.T m f = f := by
  apply Subtype.ext
  funext z
  rw [R.eval]
  change (d.factor l z)⁻¹ ^ m * f.val ((translation d l).point z) = f.val z
  rw [translation_point, (thetaPiece_mem_iff.mp f.property).2 l z, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (d.factor_nonzero l z), one_pow, one_mul]

/-- Every wall functional is compatible with every theta pullback along a lattice translation. -/
theorem translation_compatible {d : Data} {l : ℤ × ℤ}
    (R : ThetaPullback (translation d l)) (c : Walls d) (m : ℕ) :
    CompatibleAt R c c m := by
  unfold CompatibleAt
  ext f
  change wallValue c m f = (1 : ℂ)^2 • wallValue c m (R.T m f)
  rw [translation_thetaPullback_apply R, one_pow, one_smul]

end Marking

end FormalNeighborhoods
