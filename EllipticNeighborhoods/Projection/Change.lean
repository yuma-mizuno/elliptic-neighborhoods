module

public import EllipticNeighborhoods.Completion.Weight
public import EllipticNeighborhoods.Projection.Basis

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

variable {d : Data}

/-- Existence and uniqueness of the change of basis at every lower period. -/
theorem existsUnique_changeOfBasis (h : Walls d) (u : ℂ) (hu : u.im < 0) :
    ∃! B, ChangeOfBasis h completion u B := by
  obtain ⟨J, hd, hJ⟩ := completion_variation h u hu
  exact existsUnique_changeOfBasis_of_derivative h completion u J hJ hd

theorem ChangeOfBasis.weight {h : Walls d} {u : ℂ} {B : Sections d ≃ₗ[ℂ] Sections d}
    (hb : ChangeOfBasis h completion u B) (s : Sections d) :
    pair (Walls.weight (completion h u)) (B s) = pair (Walls.weight h) s := by
  obtain ⟨_, J, hd, hJ⟩ := hb
  rw [← completion_variation_weight h u J hd]
  exact (hJ s).2 _

end EllipticNeighborhoods
