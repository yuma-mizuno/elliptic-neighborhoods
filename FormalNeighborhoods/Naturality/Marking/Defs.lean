module

public import FormalNeighborhoods.Theta.Coordinates

/-!
# Changes of marking and theta pullback
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

variable {d : Data}

/-- The linear normal coefficient is the forward multiplier v′/v. -/
structure Marking (d d' : Data) where
  degree : d.n = d'.n
  α : ℂ
  t : ℂ
  r : ℂ → ℂ
  L : (ℤ × ℤ) ≃+ (ℤ × ℤ)
  scale : α ≠ 0
  regular : Differentiable ℂ r
  unit : ∀ z, r z ≠ 0
  base : ∀ l z, α * d.shift l z + t = d'.shift (L l) (α * z + t)
  normal : ∀ l z, r (d.shift l z) * d.factor l z = d'.factor (L l) (α * z + t) * r z

/-- Pullback along a marking on each theta space and on finite vectors, preserving the scalar
coordinate. -/
structure ThetaPullback {d d' : Data} (A : Marking d d') where
  T : ∀ m, ThetaPiece d' m ≃ₗ[ℂ] ThetaPiece d m
  eval : ∀ m f z, (T m f).val z = (A.r z)⁻¹ ^ m * f.val (A.α * z + A.t)
  B : ∀ M, ThetaVector d'.n M ≃ₗ[ℂ] ThetaVector d.n M
  scalar : ∀ M x, (B M x).1 = x.1
  levels : ∀ M x m (hm : m ≤ M), thetaLevel d (B M x) m hm = T m (thetaLevel d' x m hm)

/-- At height m the wall functionals correspond under pullback with the square of the boundary
scale. -/
def CompatibleAt {d' : Data} {A : Marking d d'} (P : ThetaPullback A)
    (c : Walls d) (c' : Walls d') (m : ℕ) : Prop :=
  wallValue c' m = A.α^2 • (wallValue c m).comp (P.T m).toLinearMap

end FormalNeighborhoods
