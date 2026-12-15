module

public import EllipticNeighborhoods.Hamilton.HorizontalError
public import EllipticNeighborhoods.Hamilton.HorizontalLimit

/-! The completed Gaussian fields satisfy the approximation hypothesis for the wall limit. -/

public section
noncomputable section

namespace EllipticNeighborhoods

theorem horizontalApproximation {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) : HorizontalApproximation h H :=
  fun _ hm o a b R hcenter _ hε ↦ eventually_horizontal_massBound hH hm o a b R hcenter hε

end EllipticNeighborhoods
