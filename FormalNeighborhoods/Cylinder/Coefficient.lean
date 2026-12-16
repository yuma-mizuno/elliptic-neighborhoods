module

public import FormalNeighborhoods.Cylinder.Scalar.Basic

/-!
# Scalar coefficients in the nilpotent layers

On the reduced boundary an analytic scalar function gives a regular family of germs. Dividing a
top-layer element by a power of a local parameter gives a well-defined scalar value, holomorphic
for regular families.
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

/-- The family of reduced germs associated to a scalar function on the multiplicative coordinate
plane. -/
def scalar (f : ℂ → ℂ) : Sections D (base e) 0 := by
  classical
  exact fun u ↦ if h : u ≠ 0 ∧ AnalyticAt ℂ f u then (lift_scalar e h.1 h.2).choose u else 0

theorem scalar_value {f : ℂ → ℂ} (hw : w ≠ 0) (hf : AnalyticAt ℂ f w) :
    value e w (scalar e f w) = f w := by
  unfold scalar
  rw [dite_eq_left ⟨hw,hf⟩]
  exact (lift_scalar e hw hf).choose_spec.2.self_of_nhds

theorem scalar_reg {f : ℂ → ℂ} (hw : w ≠ 0) (hf : AnalyticAt ℂ f w) :
    Reg D (base e) 0 (scalar e f) w := by
  obtain ⟨s,hs,es⟩ := lift_scalar e hw hf
  apply hs.congr
  filter_upwards [hs.eventually,eventually_eventually_nhds.mpr es,
    hf.eventually_analyticAt,eventually_ne_nhds hw] with t ht et ft nt
  unfold scalar
  rw [dite_eq_left ⟨nt,ft⟩]
  obtain ⟨hu,eu⟩ := (lift_scalar e nt ft).choose_spec
  exact value_eq e nt ht hu ((et.and eu).mono fun u h ↦ h.1.trans h.2.symm)

/-- The reduced scalar coefficient of a top-layer section relative to a parameter power, with a
default value when division is unavailable. -/
def ratio (a b : Sections D (base e) m) (t : ℂ) : ℂ := by
  classical
  exact if h : a t ^ m ∣ b t then
    value e t (cutTo D (base e t) (Nat.zero_le m) h.choose) else 0

variable {e}

theorem ratio_eq (hD : IsSmoothFormalSurface D) (hm : 0 < m)
    {a b : Sections D (base e) m} (ha : Parameter D (base e w) (a w))
    {c : Fiber D (base e w) m} (he : b w = a w ^ m * c) :
    ratio e a b w = value e w (cutTo D (base e w) (Nat.zero_le m) c) := by
  unfold ratio
  have hd : a w ^ m ∣ b w := ⟨c,he⟩
  rw [dite_eq_left hd]
  exact congrArg _ ((ha.coefficient_unique hD hm _ _).mp (hd.choose_spec.symm.trans he))

/-- The top-layer coefficient varies holomorphically when the sections are regular and the parameter
and divisibility conditions hold near the point. -/
theorem ratio_hol (hD : IsSmoothFormalSurface D) (hm : 0 < m)
    {a b : Sections D (base e) m} (hw : w ≠ 0)
    (ha : ∀ᶠ u in 𝓝 w, Parameter D (base e u) (a u))
    (hra : Reg D (base e) m a w) (hrb : Reg D (base e) m b w) (hd : a w ^ m ∣ b w) :
    DifferentiableAt ℂ (ratio e a b) w := by
  obtain ⟨c,hc,ec⟩ := regular_division (base_cont e hw) (hra.pow m) hrb hd
  apply (value_hol e hw (regular_cut hc (Nat.zero_le m))).congr_of_eventuallyEq
  filter_upwards [ha,ec] with u hu eu
  exact ratio_eq hD hm hu eu

end FormalNeighborhoods.CylinderCover
