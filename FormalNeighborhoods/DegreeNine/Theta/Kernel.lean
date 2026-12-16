module

public import FormalNeighborhoods.DegreeNine.Theta.Basis
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.RCLike.Sqrt

/-!
# Theta multiplication and the two generator actions

The structure constants of multiplication use the same normalized basis
in the two factors and in the output. The anomaly contracts their complex
conjugates with vectors of the two input heights.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open scoped ComplexConjugate
local notation "e" => Function.Periodic.qParam 1

/-- The rational translation exponent of reduced component `k` at height `m`. -/
def phase (m k : ℕ) : ℚ := (k : ℚ)^2 / (2 * m) - (k : ℚ)/2

/-- The diagonal translation operator on height-`m` reduced components. -/
def T {m : ℕ} (x : Vec m) : Vec m :=
  fun k ↦ e (phase m k.val) * x k

/-- Transport the discrete Fourier transform to the indices of the theta basis. -/
def S {m : ℕ} (x : Vec m) : Vec m := fun k ↦
  letI : NeZero m := ⟨(Nat.zero_lt_of_lt k.isLt).ne'⟩
  let ι := ZMod.finEquiv m
  (-1 : ℂ)^(m+1) / Real.sqrt m * ZMod.dft (x ∘ ι.symm) (ι k)

/-- The principal square root of −iτ. -/
def J (τ : ℂ) : ℂ := Complex.sqrt (-Complex.I * τ)

/-- Structure constants for multiplying degree-a and degree-b theta sections.
After reduction the two degrees are a and b. -/
def kernel (τ : ℂ) {a b : ℕ} (i : Fin a) (j : Fin b) (k : Fin (a+b)) : ℂ :=
  if hτ : 0 < τ.im then
    let f := theta τ hτ i
    let l := theta τ hτ j
    let p : TauCeti.thetaSections (a+b) τ 0 0 :=
      ⟨fun z ↦ f.val z * l.val z, by
        simpa only [add_zero] using TauCeti.mul_mem_thetaSections f.property l.property⟩
    let B := TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt k.isLt) hτ 0 0
    B.repr p k / gaussian τ (a+b) k.val
  else 0

/-- Contraction of the conjugate theta product kernel with two reduced wall vectors. -/
def pair {a b : ℕ} (τ : ℂ) (x : Vec a) (y : Vec b) : Vec (a+b) :=
  fun k ↦ ∑ i : Fin a, ∑ j : Fin b, conj (kernel τ i j k) * x i * y j

end DegreeNine
