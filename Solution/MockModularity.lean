module

public import FormalNeighborhoods.DegreeNine.Modular.Reduction
public import FormalNeighborhoods.DegreeNine.Plane.Comparison
public import FormalNeighborhoods.DegreeNine.Modular.Vector
public import FormalNeighborhoods.DegreeNine.Shadow.Depth
public import FormalNeighborhoods.DegreeNine.Fourier.Coefficients

/-!
# Solutions for degree nine

This entry point uses the normalized plane cubic and the family completion
for the reconstructed wall sequence. The scalar equations and matrix laws are in
`Completion.Component` and `Modular.Vector`. Each independent component has a separate
Fourier theorem in `Fourier.Coefficients`, with residuals checked by the Lean kernel.
-/
