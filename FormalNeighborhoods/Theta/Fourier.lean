module

public import FormalNeighborhoods.Theta.Coordinates

/-!
# Fourier coefficients of theta sections and their products
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open scoped ComplexConjugate Numerals

/-- The k-th coordinate of a product of two normalized theta basis sections. -/
def productCoeff (d : Data) (a b : ℕ) (i : Fin (d.n*a)) (j : Fin (d.n*b))
    (k : Fin (d.n*(a+b))) : ℂ :=
  let f := sigma d a i
  let g := sigma d b j
  let fg : TauCeti.thetaSections (d.n*(a+b)) d.τ 0 0 :=
    ⟨fun z ↦ f.val z * g.val z, by
      simpa only [Nat.mul_add, add_zero] using TauCeti.mul_mem_thetaSections f.property g.property⟩
  let B := TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt k.isLt) d.hτ 0 0
  B.repr fg k / Complex.exp (kappa * d.τ * (k.val : ℂ)^2 / (2 * d.n * ((a : ℂ) + b)))

/-- The summand of `M*(u)` with indices `p` and `k − p`. -/
def starTerm (d : Data) (u : ℂ) (a b : ℕ) (i : Fin (d.n*a)) (j : Fin (d.n*b))
    (k p : ℤ) : ℂ :=
  if p % (↑(d.n*a) : ℤ) = i.val ∧ (k-p) % (↑(d.n*b) : ℤ) = j.val then
    Complex.exp (-kappa * u * (((a : ℂ) + b) * p - a * (k : ℂ))^2 /
      (2 * d.n * a * b * ((a : ℂ) + b)))
  else 0

/-- The series expansion of the conjugate theta multiplication matrix. -/
def ProductFormula (d : Data) : Prop :=
  ∀ (u : ℂ) (hu : u.im < 0) (a b : ℕ) (i : Fin (d.n*a)) (j : Fin (d.n*b))
      (k : Fin (d.n*(a+b))),
    let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
    HasSum (starTerm d u a b i j k.val) (conj (productCoeff e a b i j k))

/-- A single term of the Tate theta basis expansion on the additive cover. -/
def thetaTerm (d : Data) (m : ℕ) (j : Fin (d.n*m)) (z : ℂ) (p : ℤ) : ℂ :=
  if p % (↑(d.n*m) : ℤ) = j.val then
    Complex.exp (kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * z))
  else 0

end FormalNeighborhoods
