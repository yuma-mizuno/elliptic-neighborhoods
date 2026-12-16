module

public import FormalNeighborhoods.Cylinder.Invariant

/-!
# Coordinate laws for deck transformations

The invertibility of a deck map forces a nonzero leading normal factor. Commutation with the
unit translation then gives periodicity of the normal factor and of the increment in the base
coordinate.
-/

public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff


variable {D E F : Diagram} {i j k : ℕ}
open LocallyRingedSpace holomorphicStructureSheaf Function.Periodic
variable {d : Data}


open PowerSeries FormalNeighborhoods.Quotient
variable {a b : formalPlane ≅ formalPlane}

/-- A formal-plane automorphism with coordinate series has a nowhere-zero leading transverse
coefficient. -/
theorem normal_nonzero {Z V W T : Series} (h : HasCoordinates b.hom Z V)
    (hi : HasCoordinates b.inv W T) (z : ℂ) : coeff 1 V z ≠ 0 := by
  obtain ⟨ez,ev,hv⟩ := h.regular
  obtain ⟨ew,et,ht⟩ := hi.regular
  have hc := h.comp hi ez ev hv ew et ht
  rw [b.hom_inv_id] at hc
  have he := (hc.injective HasCoordinates.identity).2
  have e := Series.coeff_pull_of_vanish (Z := Z) (V := V) (F := T) (z := z)
    (congrFun hv z) 1 (fun j hj ↦ by rw [Nat.lt_one_iff.mp hj,ht])
  rw [he,coeff_one_X,Pi.one_apply] at e
  intro hn
  simp [hn] at e

/-- Commutation with the unit translation makes the base increment and normal factor period one. -/
theorem deck_periodicity (ha : HasCoordinates a.hom (Series.base + 1) PowerSeries.X)
    {B : ChartMap} (hb : HasCoordinates b.hom B.Z (PowerSeries.X * B.R))
    (hc : a.hom ≫ b.hom = b.hom ≫ a.hom) :
    PeriodicSeries (B.Z - Series.base) ∧ PeriodicSeries B.R := by
  obtain ⟨ez,ev,hv⟩ := ha.regular
  obtain ⟨ew,et,ht⟩ := hb.regular
  have h := ha.comp hb ez ev hv ew et ht
  rw [hc] at h
  have he := h.injective (hb.comp ha ew et ht ez ev hv)
  have e1 : Entire 1 := by
    intro i z
    rw [coeff_one]
    split <;> exact analyticAt_const
  change _ = B.act (Series.base + 1) ∧ _ = B.act PowerSeries.X at he
  rw [B.act_add Entire.base e1, B.act_base, B.act_one, B.act_transverse] at he
  constructor
  · intro i z
    have e := first_pull B.Z i z
    have eb := first_pull Series.base i z
    rw [he.1,map_add,Pi.add_apply] at e
    rw [Series.pull_base_eq,map_add,Pi.add_apply] at eb
    simp only [map_sub,Pi.sub_apply]
    linear_combination eb - e
  · intro i z
    have e := first_pull (PowerSeries.X * B.R) (i+1) z
    rw [he.2,coeff_succ_X_mul] at e
    exact e.symm

theorem inverse_shift {s : ℂ}
    (hb : ∀ m x, axis m ((component b.hom m).base x) = axis m x + s) :
    ∀ m x, axis m ((component b.inv m).base x) = axis m x + (-s) := by
  intro m x
  have e := hb m ((component b.inv m).base x)
  have he : (component b.hom m).base ((component b.inv m).base x) = x :=
    congrArg (fun u ↦ (component u m).base x) b.inv_hom_id
  rw [he] at e
  exact eq_sub_iff_add_eq.mpr e.symm |>.trans (sub_eq_add_neg _ _)

end FormalNeighborhoods.CylinderCover
