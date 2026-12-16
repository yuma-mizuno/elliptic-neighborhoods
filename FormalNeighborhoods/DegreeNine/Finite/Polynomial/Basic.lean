module

public import FormalNeighborhoods.DegreeNine.Cusp.JetPrecision

/-!
Finite Laurent polynomials used in coefficient certificates. The denominator
is stored minus one, and exponents use the ramified coordinate of width 1080.
The semantics adds terms with repeated indices. Correctness does not depend
on the lists being sorted or their keys being distinct.
-/

@[expose] public section
namespace DegreeNine.Finite

/-- A list of exponent and integer numerator pairs for a finite Laurent polynomial. -/
abbrev Terms := List (ℤ × ℤ)

/-- A finite rational Laurent polynomial represented by integer terms with a common positive
denominator. -/
structure Poly where
  pred : ℕ
  terms : Terms
  deriving Inhabited, Repr, DecidableEq

namespace Poly

/-- The common positive denominator of the terms of a finite Laurent polynomial. -/
def den (P : Poly) : ℕ := P.pred + 1
/-- The zero Laurent polynomial, represented by an empty term list. -/
def zero : Poly := ⟨0, []⟩
/-- The Laurent monomial of exponent `n` and integer coefficient `z`. -/
def single (n z : ℤ) : Poly := ⟨0, [(n,z)]⟩

/-- Merge one integer term into the right-hand term list, combining equal exponents when
encountered. -/
def mergeRight (i a : ℤ) (xs : Terms) (cont : Terms → Terms) : Terms → Terms
  | [] => (i,a)::xs
  | (j,b)::ys =>
    if i < j then (i,a)::cont ((j,b)::ys)
    else if j < i then (j,b)::mergeRight i a xs cont ys
    else if a+b = 0 then cont ys else (i,a+b)::cont ys

/-- Add integer Laurent term lists with a common denominator by merging their exponents. -/
def merge : Terms → Terms → Terms
  | [] => id
  | (i,a)::xs => mergeRight i a xs (merge xs)

/-- Multiply the integer numerators of a Laurent term list by `a`. -/
def scaled (a : ℤ) (xs : Terms) : Terms :=
  if a = 1 then xs else xs.map fun t ↦ (t.1, a*t.2)

/-- Add two Laurent polynomials by expressing their terms over a common denominator. -/
def add (P Q : Poly) : Poly :=
  if P.terms.isEmpty then Q else if Q.terms.isEmpty then P else
  if P.pred = Q.pred then ⟨P.pred, merge P.terms Q.terms⟩ else
  let d := Nat.lcm P.den Q.den
  ⟨d-1, merge (scaled (d/P.den : ℕ) P.terms) (scaled (d/Q.den : ℕ) Q.terms)⟩

/-- Multiply a finite Laurent polynomial by the cusp monomial with exponent `s`
and coefficient `z / d`. -/
def shift (P : Poly) (s z : ℤ) (d : ℕ) : Poly :=
  if d = 0 ∨ z = 0 then zero else
    ⟨P.den*d-1, P.terms.map fun t ↦ (s+t.1,z*t.2)⟩

/-- Discard terms of cusp exponent strictly greater than `B`. -/
def cut (P : Poly) (B : ℤ) : Poly :=
  ⟨P.pred, P.terms.filter fun t ↦ t.1 ≤ B⟩

/-- The convolution of integer Laurent term lists retaining only contributions of exponent at most
`B`. -/
def conv (B : ℤ) (ys : Terms) : Terms → Terms
  | [] => []
  | (i,a)::xs =>
    merge (ys.filterMap fun t ↦ if i+t.1 ≤ B then some (i+t.1,a*t.2) else none) (conv B ys xs)

/-- Check the exponent order once for a whole product. Equal exponents
are allowed. Unsorted inputs still use the unrestricted convolution. -/
def increasing (a : ℤ) : Terms → Bool
  | [] => true
  | (n,_)::xs => decide (a ≤ n) && increasing n xs

/-- Test whether the exponents in a Laurent term list are nondecreasing. -/
def ordered : Terms → Bool
  | [] => true
  | (n,_)::xs => increasing n xs

/-- Translate one sorted row of the convolution. Once the exponent
exceeds the cutoff, no further pair in this row contributes. -/
def translateCut (B i a : ℤ) : Terms → Terms
  | [] => []
  | (j,b)::ys => if i+j ≤ B then (i+j,a*b)::translateCut B i a ys else []

/-- Truncated convolution that uses the exponent order of the right-hand term list to stop each row
at the cutoff. -/
def convCut (B : ℤ) (ys : Terms) : Terms → Terms
  | [] => []
  | (i,a)::xs => merge (translateCut B i a ys) (convCut B ys xs)

/-- The Laurent polynomial product truncated at cusp exponent `B`. -/
def mul (P Q : Poly) (B : ℤ) : Poly :=
  ⟨P.den*Q.den-1, if ordered Q.terms then convCut B Q.terms P.terms
    else conv B Q.terms P.terms⟩

/-- Interpret integer Laurent terms over denominator `d` as a formal cusp series, adding repeated
exponents. -/
noncomputable def eval (d : ℕ) (xs : Terms) : CuspSeries :=
  (xs.map fun t ↦ (HahnSeries.single t.1 ((t.2 : ℚ)/d) : CuspSeries)).sum

/-- Interpret the finite rational Laurent polynomial as a formal Laurent series. -/
noncomputable def series (P : Poly) := eval P.den P.terms

end Poly

/-- Finite cusp polynomials indexed by radial order and integer Fourier mode. -/
abbrev Jet := List ((ℕ × ℤ) × Poly)

/-- The finite cusp polynomial at radial order `j` and Fourier mode `p`. -/
def Jet.poly (U : Jet) (j : ℕ) (p : ℤ) : Poly :=
  U.foldr (fun t P ↦ if t.1 = (j,p) then t.2.add P else P) Poly.zero

/-- The cusp Laurent series stored at radial order `j` and Fourier mode `p` of a finite jet. -/
noncomputable def Jet.series (U : Jet) (j : ℕ) (p : ℤ) := (U.poly j p).series

/-- The cusp exponent cutoff at which the finite wall row is compared with the formal row. -/
def cutoff (m : ℕ) : ℤ := 1080 * (10 + 6*(5-(m : ℤ)))

/-- The cusp exponent budget at radial order `j` in the test at height `m`. -/
def jetCutoff (m j : ℕ) : ℤ := cutoff m + 120 + 1215*((m : ℤ)-j)

end DegreeNine.Finite
