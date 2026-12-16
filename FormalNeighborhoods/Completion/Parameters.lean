module

public import FormalNeighborhoods.Completion.Equation
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Holomorphic wall families and finite changes of basis
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open Filter
open scoped Topology ComplexConjugate

variable {d : Data}

/-- The positive part is the inverse transpose of the derivative of C on all walls.
The scalar correction uses the original h. -/
def ChangeOfBasis (h : Walls d) (C : Walls d → Walls d) (u : ℂ) (j : ℕ)
    (B : ThetaVector d.n j ≃ₗ[ℂ] ThetaVector d.n j) : Prop :=
  ∃ J : Walls d →ₗ[ℂ] Walls d,
    (∀ ξ : Walls d, ∀ m k, HasDerivAt (fun t : ℂ ↦ C (h + t • ξ) m k) (J ξ m k) 0) ∧
    ∀ x, (B x).1 = x.1 + pair (d := d) (fun m i ↦ (m : ℂ) * h m i) x / (kappa * (d.τ - u)) ∧
      ∀ ξ, pair (J ξ) (B x) = pair ξ x

/-- A period together with r auxiliary complex parameters. -/
abbrev Parameters (r : ℕ) := ℂ × (Fin r → ℂ)

/-- A holomorphic family of wall coefficients over an open parameter domain. -/
structure WallFamily (n r : ℕ) where
  positive : 0 < n
  domain : Set (Parameters r)
  isOpen : IsOpen domain
  upper : ∀ p ∈ domain, 0 < p.1.im
  walls : Parameters r → (m : ℕ) → Fin (n * m) → ℂ
  holomorphic : ∀ m k, AnalyticOnNhd ℂ (fun p ↦ walls p m k) domain

variable {n r a b : ℕ}
namespace WallFamily
variable (F : WallFamily n r)

/-- The degree and period at a point of the family. -/
def data (p : Parameters r) (hp : p ∈ F.domain) : Data :=
  ⟨n, F.positive, p.1, F.upper p hp⟩
/-- The family domain times the lower half-plane for the independent variable u. -/
def extendedDomain : Set (Parameters r × ℂ) :=
  {q | q.1 ∈ F.domain ∧ q.2.im < 0}

/-- Compact-uniform convergence as Im u → −∞ with no restriction on Re u. -/
def HasLimit {E : Type} [UniformSpace E] (g : Parameters r → ℂ → E)
    (f : Parameters r → E) : Prop :=
  ∀ K ⊆ F.domain, IsCompact K →
    TendstoUniformlyOn (fun (u : ℂ) p ↦ g p u) f (comap Complex.im atBot) K

/-- A jointly holomorphic family of completions with locally uniform limits for each
coefficient. -/
def IsHolomorphicCompletion
    (H : Parameters r → ℂ → (m : ℕ) → Fin (n*m) → ℂ) : Prop :=
  (∀ p ∉ F.domain, H p = 0) ∧
  (∀ p hp, IsCompletion (d := F.data p hp) (F.walls p) (H p)) ∧
  (∀ m k, AnalyticOnNhd ℂ (fun q ↦ H q.1 q.2 m k) F.extendedDomain) ∧
  (∀ m k, F.HasLimit (fun p u ↦ H p u m k) (fun p ↦ F.walls p m k))
end WallFamily

namespace WallFamily
variable (F : WallFamily n r)

/-- The finite-height change of basis at a fixed parameter and lower half-plane point. -/
def IsChange (j : ℕ) (p : Parameters r) (hp : p ∈ F.domain) (u : ℂ)
    (B : ThetaVector n j ≃ₗ[ℂ] ThetaVector n j) : Prop :=
  let d := F.data p hp
  ChangeOfBasis (d := d) (F.walls p) (fun h ↦ completion (d := d) h u) u j B

/-- The unique restriction to finite height, specified on the extended domain. -/
def change (j : ℕ) (p : Parameters r) (u : ℂ) : ThetaVector n j ≃ₗ[ℂ] ThetaVector n j := by
  classical
  letI : Nonempty (ThetaVector n j ≃ₗ[ℂ] ThetaVector n j) := ⟨LinearEquiv.refl ℂ _⟩
  exact if hp : p ∈ F.domain then Classical.epsilon (F.IsChange j p hp u)
    else LinearEquiv.refl ℂ _

/-- Transpose of the linearized anomaly with the scalar row included. -/
def connection (j : ℕ) (p : Parameters r) (u : ℂ) : ThetaVector n j →ₗ[ℂ] ThetaVector n j := by
  classical
  exact if hp : p ∈ F.domain then
    let d := F.data p hp
    let c : Walls d := completion (d := d) (F.walls p) u
    let Y := (p.1 - u) / (2 * Complex.I)
    ∑ i : ThetaIndex n j,
      let read : ThetaVector n j →ₗ[ℂ] ℂ :=
        (LinearMap.proj i).comp (LinearMap.snd ℂ ℂ (ThetaIndex n j → ℂ))
      let col : ThetaVector n j :=
        ((i.1.val : ℂ) * c i.1.val i.2 / (8 * Real.pi * Complex.I * Y ^ 2),
          fun k ↦ deriv (fun z : ℂ ↦ anomaly d u
            (c + z • (ThetaVector.extend (j := j) (Pi.single k 1) : Walls d)) i.1.val i.2) 0)
      read.smulRight col
  else 0

/-- Apply the inverse basis change to each input and the forward change to the output. -/
def transport (α : Parameters r → ThetaProduct n a b) (p : Parameters r) (u : ℂ) :
    ThetaProduct n a b := by
  classical
  exact if (p, u) ∈ F.extendedDomain then
    ((F.change a p u).arrowCongr ((F.change b p u).arrowCongr (F.change (a+b) p u))) (α p)
  else 0

/-- The boundary value problem is stated independently of the transport formula. -/
def IsProductCompletion (α : Parameters r → ThetaProduct n a b)
    (β : Parameters r → ℂ → ThetaProduct n a b) : Prop :=
  (∀ q : Parameters r × ℂ, q ∉ F.extendedDomain → β q.1 q.2 = 0) ∧
  (∀ x y, AnalyticOnNhd ℂ (fun q ↦ β q.1 q.2 x y) F.extendedDomain) ∧
  (∀ x y, F.HasLimit (fun p u ↦ β p u x y) (fun p ↦ α p x y)) ∧
  ∀ p ∈ F.domain, ∀ u : ℂ, u.im < 0 → ∀ x y, HasDerivAt (fun w ↦ β p w x y)
    (β p u (F.connection a p u x) y + β p u x (F.connection b p u y) -
      F.connection (a+b) p u (β p u x y)) u

end WallFamily

end FormalNeighborhoods
