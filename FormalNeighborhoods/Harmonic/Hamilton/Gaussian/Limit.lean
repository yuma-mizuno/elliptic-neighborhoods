module

public import FormalNeighborhoods.Harmonic.Hamilton.Horizontal.Error
public import FormalNeighborhoods.Harmonic.Hamilton.Horizontal.Limit

/-! The completed Gaussian fields satisfy the approximation hypothesis for the wall limit. -/

public section
noncomputable section

namespace FormalNeighborhoods

theorem horizontalApproximation {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) : HorizontalApproximation h H :=
  fun _ hm o a b R hcenter _ hε ↦ eventually_horizontal_massBound hH hm o a b R hcenter hε

end FormalNeighborhoods
