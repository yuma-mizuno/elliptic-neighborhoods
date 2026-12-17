module

public import FormalNeighborhoods.Theta.Fourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The quadratic anomaly and the lower half-plane equation
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open Filter
open scoped Topology ComplexConjugate Numerals

variable {d : Data}

/-- Quadratic anomaly from the conjugate theta product at the reflected period. -/
def anomaly (d : Data) (u : ℂ) (ξ : Walls d) (m : ℕ) (k : Fin (d.n*m)) : ℂ :=
  if hu : u.im < 0 then
    let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
    let Y := (d.τ - u) / (2 * Complex.I)
    let rootY := Complex.exp (Complex.log Y / 2)
    (Real.sqrt (2 * d.n) : ℂ) / (32 * Real.pi * Complex.I * Y * rootY) *
      ∑ a : Fin m,
        let b := m-a.val
        let r : Fin (d.n*(a.val+b)) := k.cast (by rw [Nat.add_sub_of_le a.isLt.le])
        (Real.sqrt ((m : ℝ) * a.val * b) : ℂ) *
          ∑ i : Fin (d.n*a.val), ∑ j : Fin (d.n*b),
            conj (productCoeff e a.val b i j r) * ξ a.val i * ξ b j
  else 0

/-- The lower half-plane differential equation with prescribed limit at −i∞ and zero extension. -/
structure IsCompletion (h : Walls d) (H : ℂ → Walls d) : Prop where
  outside : ∀ u, 0 ≤ u.im → H u = 0
  equation : ∀ m k u, u.im < 0 →
    HasDerivAt (fun w ↦ H w m k) (anomaly d u (H u) m k) u
  initial : ∀ m k, Tendsto (fun u ↦ H u m k)
    (comap (fun u : ℂ ↦ u.im) atBot) (𝓝 (h m k))

/-- The normalized solution of the completion equation for a fixed period. -/
def completion (h : Walls d) : ℂ → Walls d := Classical.epsilon (IsCompletion h)

theorem anomaly_one (u : ℂ) (h : Walls d) (k : Fin (d.n*1)) :
    anomaly d u h 1 k = 0 := by
  simp [anomaly]

end FormalNeighborhoods
