module

public import FormalNeighborhoods.Cylinder.Extension

/-!
# Formal coordinates on the punctured cylinder

Compatible lifts of the multiplicative coordinate and a transverse parameter form a coordinate
system at all orders. Section values at the missing origin are fixed by zero extension.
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


variable {m : ℕ} {e : Quotient.elliptic d ≅ D.obj 0}

/-- Compatible sections on the punctured cylinder, extended by zero at the origin. -/
structure FormalSection (e : Quotient.elliptic d ≅ D.obj 0) where
  s : ∀ m, Sections D (base e) m
  s_zero : ∀ m, s m 0 = 0
  reg : ∀ m z, z ≠ 0 → Reg D (base e) m (s m) z
  compat : ∀ {i j : ℕ} (h : i ≤ j) z, z ≠ 0 → cutTo D (base e z) h (s j z) = s i z

attribute [simp] FormalSection.s_zero

@[ext] theorem FormalSection.ext {a b : FormalSection e}
    (h : ∀ m z, z ≠ 0 → a.s m z = b.s m z) : a = b := by
  have hs : a.s = b.s := by
    funext m z
    by_cases hz : z = 0
    · subst z
      simp
    · exact h m z hz
  cases a
  cases b
  cases hs
  rfl

@[simp] theorem FormalSection.cut_s (a : FormalSection e) {i j : ℕ} (h : i ≤ j) (z : ℂ) :
    cutTo D (base e z) h (a.s j z) = a.s i z := by
  by_cases hz : z = 0
  · subst z
    simp
  · exact a.compat h z hz

/-- A compatible choice of extensions by successive orders of a regular first-order section, on the
punctured cylinder. -/
def prolong (hD : IsSmoothFormalSurface D) (a : Good e 1) : ∀ m, Good e m :=
  fun m ↦ by
    induction m with
    | zero => exact ⟨fun u ↦ cutTo D (base e u) (Nat.zero_le 1) (a.val u),
        fun u hu ↦ regular_cut (a.property u hu) _⟩
    | succ n ih =>
      cases n with
      | zero => exact a
      | succ k => exact (extend_one hD ih).choose

/-- Extend a regular first-order section to all orders on the punctured cylinder, with value zero at
the origin. -/
def extend_all (hD : IsSmoothFormalSurface D) (a : Good e 1) : FormalSection e where
  s m z := if z = 0 then 0 else (prolong hD a m).val z
  s_zero _ := ite_eq_left rfl
  reg m z hz := ((prolong hD a m).property z hz).congr <|
    (eventually_ne_nhds hz).mono fun _ ht ↦ (ite_eq_right ht).symm
  compat := by
    intro i j h z hz
    simp only [ite_eq_right hz]
    induction j,h using Nat.le_induction with
    | base => rw [cutTo_self]; rfl
    | succ j hj ih =>
      have he : cutTo D (base e z) (Nat.le_succ j) ((prolong hD a (j+1)).val z) =
          (prolong hD a j).val z := by
        cases j with
        | zero => rfl
        | succ k => exact (extend_one hD (prolong hD a (k+1))).choose_spec z hz
      rw [← cutTo_trans D _ hj (Nat.le_succ j),RingHom.comp_apply,he,ih]

private theorem extend_all_apply_of_ne (hD : IsSmoothFormalSurface D) (a : Good e 1)
    (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (extend_all hD a).s m z = (prolong hD a m).val z :=
  ite_eq_right hz

/-- A pair of compatible formal sections giving a base coordinate on the reduced boundary and a
parameter in every thickening. -/
structure Coordinates (e : Quotient.elliptic d ≅ D.obj 0) where
  W : FormalSection e
  T : FormalSection e
  val : ∀ w, w ≠ 0 → value e w (W.s 0 w) = w
  par : ∀ m w, w ≠ 0 → Parameter D (base e w) (T.s m w)

/-- A smooth formal surface with an elliptic marking admits both formal coordinates on the punctured
cylinder. -/
theorem coordinates (hD : IsSmoothFormalSurface D) (e : Quotient.elliptic d ≅ D.obj 0) :
    Nonempty (Coordinates e) := by
  let w : Good e 0 := ⟨scalar e id,fun _ hu ↦ scalar_reg e hu analyticAt_id⟩
  obtain ⟨b,hb⟩ := extend_one hD w
  obtain ⟨a,ha,pa⟩ := generator e hD
  let v : Good e 1 := ⟨a,ha⟩
  refine ⟨⟨extend_all hD b,extend_all hD v,fun u hu ↦ ?_,fun m u hu ↦ ?_⟩⟩
  · rw [extend_all_apply_of_ne hD b 0 hu]
    exact (congrArg (value e u) (hb u hu)).trans (scalar_value e hu analyticAt_id)
  · let T := extend_all hD v
    change Parameter D _ (T.s m u)
    cases m with
    | zero =>
      rw [extend_all_apply_of_ne hD v 0 hu]
      exact (pa u hu).reduce hD (Nat.zero_le 1)
    | succ m =>
      apply Parameter.lift hD (Nat.succ_pos m) Nat.one_pos
      rw [T.compat _ _ hu]
      rw [extend_all_apply_of_ne hD v 1 hu]
      exact pa u hu

end FormalNeighborhoods.CylinderCover
