module

public import FormalNeighborhoods.Theta.Cubic.Presentation
public import FormalNeighborhoods.Theta.WeierstrassPresentation
public import FormalNeighborhoods.Theta.QuarticPresentation

/-! # Complete intersection presentations of the theta rings in degrees at most four -/

public section
noncomputable section
namespace FormalNeighborhoods

/-- The low-degree theta rings admit weighted complete intersection presentations. -/
theorem exists_thetaCone {d : Data} (hn : d.n ≤ 4) : ∃ r k, Nonempty (ThetaCone d r k) := by
  have hd : d.n = 1 ∨ d.n = 2 ∨ d.n = 3 ∨ d.n = 4 := by have := d.hn; omega
  rcases hd with h | h | h | h
  · exact ⟨3, 1, WeierstrassPresentation.exists_thetaCone_degree_one_or_two d (Or.inl h)⟩
  · exact ⟨3, 1, WeierstrassPresentation.exists_thetaCone_degree_one_or_two d (Or.inr h)⟩
  · exact ⟨3, 1, CubicPresentation.exists_thetaCone_degree_three d h⟩
  · exact ⟨4, 2, QuarticPresentation.exists_thetaCone_degree_four d h⟩

end FormalNeighborhoods