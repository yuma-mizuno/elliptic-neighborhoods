module

public import FormalNeighborhoods.DegreeNine.Completion.Construction

/-!
# Scalar primitives for the completion

At a fixed period and height the derivative of one completed component
uses only lower-height components. Its limit at the lower end normalizes
the primitive and fixes it uniquely.
-/

@[expose] public section
noncomputable section

namespace DegreeNine

open FormalNeighborhoods (IsNormalizedPrimitive)
open Filter
open scoped Topology ComplexConjugate

/-- In height `m`, the scalar source only uses the two strictly lower
heights from each ordered positive splitting. -/
def source (m : ℕ) (k : Fin m) (τ u : ℂ) (x : (a : ℕ) → a < m → Fin a → ℂ) : ℂ :=
  let Y := (τ - u) / (2 * Complex.I)
  let root := Complex.sqrt Y
  3 * (Real.sqrt 2 : ℂ) / (32 * Real.pi * Complex.I * Y * root) *
    ∑ a : Fin m,
      if ha : 0 < a.val then
        let b := m-a.val
        let r : Fin (a.val+b) := k.cast (by rw [Nat.add_sub_of_le a.isLt.le])
        (Real.sqrt ((m : ℝ) * a.val * b) : ℂ) *
          ∑ i : Fin a.val, ∑ j : Fin b,
            conj (kernel (conj u) i j r) * x a.val a.isLt i * x b (by dsimp only [b]; omega) j
      else 0

/-- Select the scalar primitive for one component from the primitives at
strictly lower heights. The holomorphic part fixes its integration constant. -/
def H (m : ℕ) (k : Fin m) (τ : ℂ) : ℂ → ℂ :=
  Classical.epsilon (IsNormalizedPrimitive τ (fun u ↦ source m k τ u (fun a _ha i ↦ H a i τ u)) (g τ m k))
termination_by m
decreasing_by exact _ha

private theorem source_of_levels (m : ℕ) (k : Fin m) (τ u : ℂ) (x : Levels) :
    source m k τ u (fun a _ i ↦ x a i) = anomaly τ u x m k := by
  dsimp only [source, anomaly]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : 0 < a.val
  · simp only [dite_eq_left ha, pair]
  · have h₀ : a.val = 0 := by omega
    simp [h₀]

private theorem source_of_lower (m : ℕ) (k : Fin m) (τ u : ℂ)
    (hl : ∀ a < m, ∀ i : Fin a, H a i τ u = completed τ u a i) :
    source m k τ u (fun a _ i ↦ H a i τ u) = anomaly τ u (completed τ u) m k :=
  (congrArg (source m k τ u) (funext fun a ↦ funext fun ha ↦ funext fun i ↦ hl a ha i)).trans
    (source_of_levels m k τ u (completed τ u))

private theorem completed_scalar_of_lower (m : ℕ) (k : Fin m) (τ : ℂ)
    (hl : ∀ a < m, ∀ (i : Fin a) (u : ℂ), H a i τ u = completed τ u a i) :
    IsNormalizedPrimitive τ (fun u ↦ source m k τ u (fun a _ i ↦ H a i τ u)) (g τ m k)
      (fun u ↦ completed τ u m k) where
  outside u hu := congrFun (congrFun (completed_spec.outside τ u hu) m) k
  limit hτ := completed_spec.pointwise_limit hτ m k
  deriv hτ u hu := by
    rw [source_of_lower m k τ u (fun a ha i ↦ hl a ha i u)]
    exact completed_spec.equation m τ u hτ hu k

private theorem scalar_unique_of_lower (m : ℕ) (k : Fin m) (τ : ℂ)
    (hl : ∀ a < m, ∀ (i : Fin a) (u : ℂ), H a i τ u = completed τ u a i) :
    ∃! f : ℂ → ℂ,
      IsNormalizedPrimitive τ (fun u ↦ source m k τ u (fun a _ i ↦ H a i τ u)) (g τ m k) f := by
  have h := completed_scalar_of_lower m k τ hl
  exact ⟨_, h, fun _ hf ↦ hf.unique h⟩

/-- The scalar primitive is the corresponding component of the vector-valued completion. -/
theorem H_eq (m : ℕ) (k : Fin m) (τ u : ℂ) : H m k τ u = completed τ u m k := by
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    have h := scalar_unique_of_lower m k τ ih
    have he := h.unique (Classical.epsilon_spec h.exists) (completed_scalar_of_lower m k τ ih)
    rw [H]
    exact congrFun he u

/-- The lower-height source and the holomorphic boundary value determine a unique scalar
completion. -/
theorem scalar_unique (m : ℕ) (k : Fin m) (τ : ℂ) :
    ∃! f : ℂ → ℂ,
      IsNormalizedPrimitive τ (fun u ↦ source m k τ u (fun a _ i ↦ H a i τ u)) (g τ m k) f :=
  scalar_unique_of_lower m k τ (fun a _ i u ↦ H_eq a i τ u)

/-- The scalar source evaluated on lower-height primitives is the corresponding component of the
vector-valued anomaly. -/
theorem source_eq (m : ℕ) (k : Fin m) (τ u : ℂ) :
    source m k τ u (fun a _ i ↦ H a i τ u) = anomaly τ u (completed τ u) m k :=
  source_of_lower m k τ u (fun a _ i ↦ H_eq a i τ u)

end DegreeNine
