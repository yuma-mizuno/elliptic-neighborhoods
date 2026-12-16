module

public import FormalNeighborhoods.Formal.Wall.Defs

/-!
# Boundary-preserving charts and normalization
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries

/-- A substitution (z,v) ↦ (Z,vR) preserving the boundary. -/
structure ChartMap where
  Z : Series
  R : Series

/-- Pull back a series by the formal substitution (Z, vR). -/
def ChartMap.act (p : ChartMap) : Series → Series := Series.pull p.Z (X * p.R)

/-- The logarithmic Jacobian multiplied by R, expressed without division. -/
def ChartMap.logJac (G : ChartMap) : Series :=
  (G.R + euler G.R) * dz G.Z - dz G.R * euler G.Z

/-- The deck action preserves a logarithmic volume form with density u. -/
def ChartMap.IsVolume (G : ChartMap) (u : Series) : Prop :=
  Entire u ∧ PeriodicSeries u ∧ (∀ z, coeff 0 u z ≠ 0) ∧ G.act u * G.logJac = u * G.R

/-- Order M in the normal multiplier is order M + 1 in the coordinate vR. -/
def IsWallAction {d : Data} (h : Walls d) (μ : ℝ) (G : ChartMap) : Prop :=
  ∀ M : ℕ, (∃ ss, IsSlopeList d μ M ss) ∧
    ∀ ss, IsSlopeList d μ M ss →
      EqBelow (M+1) G.Z (standardStep h ss Series.base) ∧
      EqBelow (M+2) (X * G.R) (standardStep h ss X)

/-- The chart B has the prescribed marking and volume and conjugates G to the wall action at
every order. -/
def Normalizes {d : Data} (G : ChartMap) (u : Series) (c : ℂ → ℂ)
    (h : Walls d) (μ : ℝ) (B : ChartMap) : Prop :=
  Entire B.Z ∧ Entire B.R ∧ PeriodicSeries (B.Z - Series.base) ∧ PeriodicSeries B.R ∧
  coeff 0 B.Z = id ∧ coeff 0 B.R = c ∧
  B.logJac = u * B.R ∧
  ∀ M ss, IsSlopeList d μ M ss →
    EqBelow (M+1) (G.act B.Z) (B.act (standardStep h ss Series.base)) ∧
    EqBelow (M+2) (G.act (X * B.R)) (B.act (standardStep h ss X))

end FormalNeighborhoods
