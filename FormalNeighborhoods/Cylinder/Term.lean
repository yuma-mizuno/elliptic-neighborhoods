module

public import FormalNeighborhoods.Cylinder.Coefficient

/-!
# Scalar terms in the highest nilpotent layer

A scalar germ can be lifted arbitrarily to a higher stalk before multiplication by the top
parameter power. The resulting top-layer term depends only on the scalar germ and is regular
when the scalar and parameter are regular.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff


variable {D E F : Diagram} {i j k : ℕ}
open LocallyRingedSpace holomorphicStructureSheaf Function.Periodic
variable {d : Data}

variable (e : Quotient.elliptic d ≅ D.obj 0) {w : ℂ} {m : ℕ}

variable (hD : IsSmoothFormalSurface D)

/-- A choice of lifts of the reduced scalar germs to order `m`. -/
def upTo (m : ℕ) (f : ℂ → ℂ) : Sections D (base e) m :=
  fun u ↦ (cut_surj hD _ (Nat.zero_le m) (scalar e f u)).choose

theorem upTo_spec (f : ℂ → ℂ) (u : ℂ) :
    cutTo D (base e u) (Nat.zero_le m) (upTo e hD m f u) = scalar e f u :=
  (cut_surj hD _ _ _).choose_spec

/-- The top-layer term obtained by multiplying a lifted scalar by the top power of the local
parameter. -/
def term (a : Sections D (base e) m) (f : ℂ → ℂ) : Sections D (base e) m :=
  fun u ↦ a u ^ m * upTo e hD m f u

variable {e}

/-- Equality with a parameter power times another germ is equivalent to equality of their reduced
coefficients. -/
theorem term_eq {a : Sections D (base e) m} (hm : 0 < m)
    (ha : Parameter D (base e w) (a w))
    {f : ℂ → ℂ} {b : Fiber D (base e w) m} :
    term e hD a f w = a w ^ m * b ↔ scalar e f w = cutTo D (base e w) (Nat.zero_le m) b := by
  rw [term,ha.coefficient_unique hD hm,upTo_spec]

theorem term_reg {a : Sections D (base e) m} (hm : 0 < m) (hw : w ≠ 0)
    (ha : ∀ᶠ u in 𝓝 w, Parameter D (base e u) (a u)) (hra : Reg D (base e) m (a^m) w)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f w) :
    Reg D (base e) m (term e hD a f) w := by
  obtain ⟨b,hb,eb⟩ := lift_reg hD (base_cont e hw) (Nat.zero_le m) (scalar_reg e hw hf)
  apply (hra.mul hb).congr
  filter_upwards [ha,eb] with t ht et
  exact ((term_eq hD hm ht).mpr et.symm).symm

theorem term_sub {a : Sections D (base e) m} (hm : 0 < m) (hw : w ≠ 0)
    (ha : Parameter D (base e w) (a w)) {b : Sections D (base e) m}
    (hra : Reg D (base e) m (a^m) w) (hrb : Reg D (base e) m b w)
    (hd : a w ^ m ∣ b w) (hpa : ∀ᶠ u in 𝓝 w, Parameter D (base e u) (a u))
    {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f w) (hg : AnalyticAt ℂ g w)
    (he : ∀ᶠ u in 𝓝 w, f u - g u = ratio e a b u) :
    term e hD a f w - term e hD a g w = b w := by
  obtain ⟨c,hc,ec⟩ := regular_division (base_cont e hw) hra hrb hd
  rw [term,term,← mul_sub,ec.self_of_nhds,Pi.pow_apply,ha.coefficient_unique hD hm,
    map_sub,upTo_spec,upTo_spec]
  refine value_eq e hw ((scalar_reg e hw hf).sub (scalar_reg e hw hg))
    (regular_cut hc (Nat.zero_le m)) ?_
  filter_upwards [ec,hpa,he,hf.eventually_analyticAt,hg.eventually_analyticAt,
    eventually_ne_nhds hw] with t et ht eh ft gt nt
  rw [Pi.sub_apply,map_sub,scalar_value e nt ft,scalar_value e nt gt,eh]
  exact ratio_eq hD hm ht et

end FormalNeighborhoods.CylinderCover
