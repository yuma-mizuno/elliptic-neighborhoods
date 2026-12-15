module

public import EllipticNeighborhoods.Walls.Uniqueness
public import EllipticNeighborhoods.Walls.CutCharts

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {h h' : Walls d} {μ ν : ℝ}

theorem normalWalls_independent (hΩ : Normalized g Ω) (hh : Presents g Ω h μ)
    (hh' : Presents g Ω h' ν) : h = h' :=
  (existsUnique_presents hΩ (max μ ν)).unique
    (Presents.move_cut_forward hΩ hh (le_max_left _ _))
    (Presents.move_cut_forward hΩ hh' (le_max_right _ _))

theorem Presents.normal (hh : Presents g Ω h μ) (hΩ : Normalized g Ω) : NormalWalls g Ω h := by
  intro ν
  obtain ⟨k,hk⟩ := normalPresentation hΩ ν
  rw [normalWalls_independent hΩ hh hk]
  exact ⟨hk,fun _ h' ↦ normalWalls_independent hΩ h' hk⟩

theorem existsUnique_normalWalls (hΩ : Normalized g Ω) : ∃! h, NormalWalls g Ω h := by
  obtain ⟨h,hh⟩ := normalPresentation hΩ 0
  exact ⟨h,hh.normal hΩ,fun k hk ↦ (hh.normal hΩ 0).2 k (hk 0).1⟩

end EllipticNeighborhoods
