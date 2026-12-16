module

public import FormalNeighborhoods.DegreeNine.Finite.Polynomial.Basic

/-!
# Finite theta jets and deck corrections

A polar lift is represented by its numerator and deck numerator. Theta
monomials give their leading row, and positive-weight and weight-zero deck
corrections determine the higher rows through the prescribed cutoffs.
-/

@[expose] public section
namespace DegreeNine.Finite

/-- The Gaussian-normalized theta symbol in the test window. -/
def thetaJet (m a : ℕ) (i : ℤ) : Jet :=
  (List.range 201).filterMap fun (k : ℕ) ↦
    let p : ℤ := (k : ℤ)-100
    let q := (1080 : ℤ)*p*p/(18*(a : ℤ))
    if p % (9*(a : ℤ)) = i ∧ q ≤ jetCutoff m 0 then some ((0,p),Poly.single q 1) else none

/-- A truncated geometric series times one Laurent monomial. -/
def Poly.geometric (pred : ℕ) (n c : ℤ) (s : ℕ) (B : ℤ) : Poly :=
  if n ≤ B then
    ⟨pred, (List.range ((B-n).toNat/s+1)).map fun i ↦ (n+(s*i : ℕ),c)⟩
  else Poly.zero

/-- The zero-degree elliptic difference has a separate constant-mode
normalization. A negative mode shifts the input before summing its geometric
progression. -/
def zeroCorrection (R : Poly) (p B : ℤ) : Poly :=
  if p = 0 then Poly.zero else
    let s := 1080*p.natAbs
    R.terms.foldr (fun (n,c) P ↦
      let n' := if 0 < p then n else n+s
      let c' := if 0 < p then c else -c
      (Poly.geometric R.pred n' c' s B).add P) Poly.zero

/-- The positive-degree elliptic difference is a finite sum within its
residue class. The choice at the residue representative agrees with the
analytic solver's constant of summation. -/
def positiveCorrection (R : ℤ → Poly) (k : ℕ) (p B : ℤ) : Poly :=
  let center : ℤ := -((-p) % (k : ℤ))
  let q := (-p)/(k : ℤ)
  let c : ℤ := if q < 0 then 1 else -1
  (List.range q.natAbs).foldr (fun i P ↦
    let s := if q < 0 then center + (k*(i+1) : ℕ) else center - (k*i : ℕ)
    let e := (1080 : ℤ)*(p*p-s*s)/(2*(k : ℤ))
    ((R s).shift e c 1 |>.cut B).add P) Poly.zero

/-- The finite cusp polynomial that corrects one Fourier mode of the polar lifting equation. -/
def poleCorrection (R : ℤ → Poly) (b : ℕ) (p B : ℤ) : Poly :=
  if b = 0 then zeroCorrection (R p) p B else positiveCorrection R (9*b) p B

/-- Replace one radial row of a finite cusp jet by the given Fourier coefficients. -/
def jetReplace (U : Jet) (j : ℕ) (G : ℤ → Poly) : Jet :=
  (U.filter fun x ↦ x.1.1 ≠ j) ++
  ((List.range 201).filterMap fun (n : ℕ) ↦
    let p : ℤ := (n : ℤ)-100
    let P := G p
    if P.terms.isEmpty then none else some ((j,p),P))

/-- Reuse the requested normal degree across all elliptic modes. -/
def Jet.row (U : Jet) (j : ℕ) : ℤ → Poly :=
  let layer := U.filter fun t ↦ t.1.1 = j
  fun p ↦ layer.foldr (fun t P ↦ if t.1.2 = p then t.2.add P else P) Poly.zero

/-- This parameterization permits the same pole recurrence for any
implementation of the ordered wall product. -/
def polarPrefix (wallProduct : ℕ → ℕ → Jet → Jet)
    (m a : ℕ) (i : ℤ) : ℕ → Jet × Jet
  | 0 => let U := thetaJet m a i; (U,U)
  | n+1 =>
    let (U,V) := polarPrefix wallProduct m a i n
    let j := n+1
    let S := wallProduct a j V
    let R := S.row j
    let G (p : ℤ) := poleCorrection R (a-j) p (jetCutoff m j)
    (jetReplace U j G,jetReplace V j fun p ↦ (G p).add ((R p).shift 0 (-1) 1))

/-- The finite polar lift of a theta generator through the prescribed radial order. -/
def polar (wallProduct : ℕ → ℕ → Jet → Jet) (m a : ℕ) (i : ℤ) : Jet × Jet :=
  polarPrefix wallProduct m a i a

/-- Pair only the stored terms of V with their complementary normal degree
and opposite mode in D. Duplicate keys contribute additively. -/
def obstructionPoly (m : ℕ) (D V : Jet) (bound : ℤ) : Poly :=
  V.foldr (fun t P ↦
    let (k,p) := t.1
    if k ≤ m ∧ |p| ≤ 100 then
      ((D.poly (m-k) (-p)).mul t.2 bound).add P
    else P) Poly.zero

end DegreeNine.Finite
