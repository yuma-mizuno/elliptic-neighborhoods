module

public import FormalNeighborhoods.DegreeNine.Completion.Primitive

/-!
# Nonholomorphy at height two

The antiholomorphic derivative of the zeroth component is already
nonzero at the point i of the upper half-plane.
-/

public section
noncomputable section

namespace DegreeNine

open scoped ComplexConjugate

/-- The completed height-two component at the indicated reduced index has a nonzero
antiholomorphic derivative. -/
theorem second_component_nonholomorphic :
    ¬ AnalyticOnNhd ℂ (fun τ ↦ H 2 0 τ (conj τ)) {τ : ℂ | 0 < τ.im} := by
  simp only [H_eq]
  intro h
  have hzero := (h Complex.I (by simp : Complex.I ∈ {τ : ℂ | 0 < τ.im})).differentiableAt
    |>.conjWirtingerDeriv_eq_zero
  have he := diagonal_anomaly 2 Complex.I (by simp) 0
  change TauCeti.conjWirtingerDeriv (fun τ ↦ completed τ (conj τ) 2 0) Complex.I 1 = _ at he
  rw [hzero] at he
  exact anomaly_I_two_ne_zero completed_spec he.symm

end DegreeNine
