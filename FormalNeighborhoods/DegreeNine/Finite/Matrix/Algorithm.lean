module

public import FormalNeighborhoods.DegreeNine.Finite.Polynomial.Basic

/-! # Finite matrix rows -/

@[expose] public section
namespace DegreeNine.Finite

/-- The ratio of the common test width 1080 to the natural width of the height-`m` obstruction
matrix. -/
def matrixRamification (m : ℕ) : ℕ := 1080/(18*m*(m-1))

/-- The obstruction matrix column for row `p` and integer lift `h`. -/
def matrixCol (m p : ℕ) (h : ℤ) : ℕ := ((p+9*h) % (9*(m : ℤ))).toNat

/-- The signed Fourier index in the numerator of the matrix entry associated with the integer lift
`h`. -/
def matrixNum (m p : ℕ) (h : ℤ) : ℤ := (m-p%m : ℕ) + 9*((m : ℤ)-1)*h

/-- The cusp exponent of the contribution of an integer lift to a matrix row. -/
def matrixExponent (m p : ℕ) (h : ℤ) : ℤ :=
  (matrixRamification m * ((matrixNum m p h)^2 - ((m-p%m : ℕ) : ℤ)^2).toNat : ℕ)

/-- The contribution of a single integer lift to a normalized matrix row, including its cusp
exponent and rational factor. -/
def matrixTerm (Y : ℕ → Poly) (m p : ℕ) (h : ℤ) : Poly :=
  (Y (matrixCol m p h)).shift (matrixExponent m p h) (matrixNum m p h) (m-p%m)

/-- The contribution of one integer lift to a normalized matrix row, restricted to the cusp cutoff.
-/
def matrixCutTerm (Y : ℕ → Poly) (m p : ℕ) (h : ℤ) : Poly :=
  if matrixExponent m p h ≤ cutoff m then (matrixTerm Y m p h).cut (cutoff m)
  else Poly.zero

/-- Multiply by a normalized cusp matrix row through the required cutoff. -/
def matrixRow (Y : ℕ → Poly) (m p : ℕ) : Poly :=
  (List.range 201).foldr (fun (i : ℕ) P ↦ (matrixCutTerm Y m p ((i : ℤ)-100)).add P) Poly.zero

end DegreeNine.Finite
