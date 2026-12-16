module

public import FormalNeighborhoods.DegreeNine.Finite.Residual.Four

/-!
# Residuals for the independent rows at height five

The three independent height-five rows satisfy the finite normalized
obstruction equations through the row cutoff.
-/

public section
namespace DegreeNine.Finite

-- Keep kernel computations sequential to bound peak memory during lake build.
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 100000

theorem residual_5_0 : residualZero 5 ⟨0,by decide⟩ = true := by decide +kernel

theorem residual_5_1 : residualZero 5 ⟨3,by decide⟩ = true := by decide +kernel

theorem residual_5_2 : residualZero 5 ⟨6,by decide⟩ = true := by decide +kernel

end DegreeNine.Finite
