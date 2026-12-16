module

public import FormalNeighborhoods.DegreeNine.Finite.Residual.Basic

/-!
# Residuals for the independent rows at height four

The three independent height-four rows satisfy the finite normalized
obstruction equations through the row cutoff.
-/

public section
namespace DegreeNine.Finite

-- Keep kernel computations sequential to bound peak memory during lake build.
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 100000

theorem residual_4_0 : residualZero 4 ⟨0,by decide⟩ = true := by decide +kernel

theorem residual_4_1 : residualZero 4 ⟨3,by decide⟩ = true := by decide +kernel

theorem residual_4_2 : residualZero 4 ⟨6,by decide⟩ = true := by decide +kernel

end DegreeNine.Finite
