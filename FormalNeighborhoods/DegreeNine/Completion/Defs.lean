module

public import FormalNeighborhoods.DegreeNine.Basic
public import FormalNeighborhoods.DegreeNine.Theta.Kernel
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# The family of normalized primitives

The variable u belongs to the lower half-plane. The boundary condition
is the reduced row at each height. Evaluation on the conjugate diagonal
turns the lower-variable derivative into an antiholomorphic derivative.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open Filter
open scoped ComplexConjugate Topology

/-- A two-variable family of reduced wall rows, indexed by the period and an independent lower
variable. -/
abbrev Family := ℂ → ℂ → Levels
local notation "ℍₒ" => UpperHalfPlane.upperHalfPlaneSet
/-- The product of the upper period half-plane and the lower completion half-plane. -/
def domain : Set (ℂ × ℂ) := {p | 0 < p.1.im ∧ p.2.im < 0}

/-- The height-`m` right-hand side of the lower-variable equation, obtained by pairing lower reduced
rows and multiplying by the stated half-period factor. -/
def anomaly (τ u : ℂ) (x : Levels) (m : ℕ) (k : Fin m) : ℂ :=
  let Y := (τ - u) / (2 * Complex.I)
  let root := Complex.sqrt Y
  3 * (Real.sqrt 2 : ℂ) / (32 * Real.pi * Complex.I * Y * root) *
    ∑ a : Fin m,
      let b := m-a.val
      let r : Fin (a.val+b) := k.cast (by rw [Nat.add_sub_of_le a.isLt.le])
      (Real.sqrt ((m : ℝ) * a.val * b) : ℂ) * pair (conj u) (x a.val) (x b) r

/-- The scalar differential equations in the lower variable at a fixed height of the completion. -/
def Equation (H : Family) (m : ℕ) : Prop :=
  ∀ (τ u : ℂ), 0 < τ.im → u.im < 0 → ∀ k : Fin m,
    HasDerivAt (fun v ↦ H τ v m k) (anomaly τ u (H τ u) m k) u

/-- The analytic family conditions for the wall completion, including the anomaly equation and a
locally uniform holomorphic limit. -/
structure IsCompletion (H : Family) : Prop where
  outside : ∀ τ u, (τ,u) ∉ domain → H τ u = 0
  analytic : ∀ m k, AnalyticOnNhd ℂ (fun p ↦ H p.1 p.2 m k) domain
  equation : ∀ m, Equation H m
  limit : ∀ m k, ∀ K ⊆ ℍₒ, IsCompact K →
    TendstoUniformlyOn (fun (u : ℂ) τ ↦ H τ u m k)
      (fun τ ↦ g τ m k) (comap Complex.im atBot) K

/-- The normalized two-variable wall completion selected by `IsCompletion`. -/
def completed : Family := Classical.epsilon IsCompletion

/-- The restriction of the completion to the lower variable equal to the conjugate of the
period. -/
def diagonal (τ : ℂ) : Levels := completed τ (conj τ)

/-- The derivative of the actual modular form on the diagonal. -/
def DiagonalEquation (m : ℕ) : Prop :=
  ∀ (τ : ℂ), 0 < τ.im → ∀ k : Fin m,
    TauCeti.conjWirtingerDeriv (fun z ↦ diagonal z m k) τ 1 =
      anomaly τ (conj τ) (diagonal τ) m k

end DegreeNine
