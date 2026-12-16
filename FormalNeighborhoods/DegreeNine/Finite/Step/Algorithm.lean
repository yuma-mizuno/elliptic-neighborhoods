module

public import FormalNeighborhoods.DegreeNine.Finite.Action

/-! # Finite ordered wall flows -/

@[expose] public section
namespace DegreeNine.Finite

/-- Add one jet to the accumulator of the finite flow sum. -/
def addJet (U V : Jet) (_ : ℕ) := V.add U

/-- The truncated exponential of the ray action on a finite jet. -/
def flow (U : Jet) (H : Ray) (a height top : ℕ) : Jet :=
  ((List.range height).foldl (init := (U,U)) fun (cur,out) i ↦
    let next := ad cur H a height top (i+1)
    (next,addJet out next top)).2

/-- The finite cusp polynomial of the ray at height `j`, shifted by the Gaussian exponent at width
1080 when the mode is integral. -/
def rayEntry (w : ℕ → ℤ → Poly) (_ : ℕ) (s : ℚ) (j : ℕ) : Poly :=
  let p : ℤ := ⌊s*j⌋
  if 0 < j ∧ (p : ℚ) = s*j then (w j p).shift (-(1080*p*p/(18*(j : ℤ)))) 1 1
  else Poly.zero

/-- The finite ray at slope `s` specified by the wall rows below height `m`. -/
def rayAt (w : ℕ → ℤ → Poly) (m : ℕ) (s : ℚ) : Ray :=
  (List.range m).map fun j ↦ (j,⌊s*j⌋,rayEntry w m s j)

/-- The window is open at the left endpoint. 60 clears all denominators up to 5. -/
def grid (N : ℕ) : List ℕ :=
  (List.range 540).filter fun i ↦ (List.range (N+1)).any fun j ↦
    decide (0 < j ∧ (((i : ℤ)-269)*j)%60 = 0)

/-- A candidate slope at an integer point of the common slope grid. -/
def slopeAt (i : ℕ) : ℚ := ((i : ℚ)-269)/60

/-- The precomputed lists of slope-grid indices for cutoffs through height five, with an empty list
above height five. -/
def gridFast : ℕ → List ℕ
  | 0 => []
  | 1 => [29,89,149,209,269,329,389,449,509]
  | 2 => [29,59,89,119,149,179,209,239,269,299,329,359,389,419,449,479,509,539]
  | 3 => [9,29,49,59,69,89,109,119,129,149,169,179,189,209,229,239,249,269,289,299,309,329,349,359,369,389,409,419,429,449,469,479,489,509,529,539]
  | 4 => [9,14,29,44,49,59,69,74,89,104,109,119,129,134,149,164,169,179,189,194,209,224,229,239,249,254,269,284,289,299,309,314,329,344,349,359,369,374,389,404,409,419,429,434,449,464,469,479,489,494,509,524,529,539]
  | 5 => [5,9,14,17,29,41,44,49,53,59,65,69,74,77,89,101,104,109,113,119,125,129,134,137,149,161,164,169,173,179,185,189,194,197,209,221,224,229,233,239,245,249,254,257,269,281,284,289,293,299,305,309,314,317,329,341,344,349,353,359,365,369,374,377,389,401,404,409,413,419,425,429,434,437,449,461,464,469,473,479,485,489,494,497,509,521,524,529,533,539]
  | _ => []

/-- The ordered product of finite wall flows on a polar jet. -/
def step (W : ℕ → ℤ → Poly) (a N m : ℕ) (U : Jet) : Jet :=
  ((gridFast N).map slopeAt).foldr (fun s V ↦ flow V (rayAt W m s) a N m) U

end DegreeNine.Finite
