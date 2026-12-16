module

public import FormalNeighborhoods.Quotient.Tower
public import FormalNeighborhoods.Naturality.Deck

/-!
# The axis and the elliptic covering map

The reduced points of every thickening carry the same additive coordinate. Translation by a
lattice vector preserves the projection to the elliptic curve, and each fiber is one lattice
orbit.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Quotient
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology TauCeti
variable {X Y Z : ComplexAnalyticSpace.{0}} {B : TopCat.{0}}

open scoped Manifold ContDiff
open closedAnalyticSubspace

/-- The additive base coordinate of a point in the formal-plane thickening. -/
def axis (m : ℕ) : (formalPlane.obj m).obj.left ≃ₜ ℂ where
  toFun x := x.down.val.1
  invFun z := ULift.up (⟨(z,0),(Analytic.on_axis m _).mpr rfl⟩ : zeroLocus (axisIdeal m))
  left_inv x := by
    apply ULift.ext
    apply Subtype.ext
    exact Prod.ext rfl ((Analytic.on_axis m _).mp x.down.property).symm
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp (continuous_subtypeVal.comp continuous_uliftDown)
  continuous_invFun := continuous_uliftUp.comp
    ((continuous_id.prodMk continuous_const).subtype_mk _)

theorem axis_succ (m : ℕ) (x : (formalPlane.obj m).obj.left) :
    axis (m+1) ((formalPlane.map (homOfLE (Nat.le_succ m))).hom.left.base x) = axis m x := by
  have hle : axisIdeal (m+1) ≤ axisIdeal m :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.le_succ (m+1)))
  have hi : (formalPlane.map (homOfLE (Nat.le_succ m))).hom = inclusion hle := by
    unfold formalPlane
    rw [Functor.ofSequence_map_homOfLE_succ]
    rfl
  erw [hi, inclusion_left, LocallyRingedSpace.uliftMap_base_apply]
  exact congrArg Prod.fst (map_base_apply _ _ x.down)

theorem axis_natural {i j : ℕ} (u : i ⟶ j) (x : (formalPlane.obj i).obj.left) :
    axis j ((formalPlane.map u).hom.left.base x) = axis i x := by
  have h := leOfHom u
  induction j, h using Nat.le_induction with
  | base =>
    rw [Subsingleton.elim u (𝟙 i),formalPlane.map_id]
    rfl
  | succ j h ih =>
    rw [Subsingleton.elim u (homOfLE h ≫ homOfLE (Nat.le_succ j)),formalPlane.map_comp]
    exact (axis_succ j _).trans (ih _)

variable (d : Data)

/-- The additive projection onto the elliptic curve is a local analytic isomorphism. -/
theorem proj_local : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω d.proj :=
  TauCeti.isLocalDiffeomorph_addQuotientMk

theorem proj_shift (l : Lattice) (z : ℂ) : d.proj (d.shift l z) = d.proj z := by
  apply d.lattice.orbitRelQuotient_mk_eq_mk_iff.mpr
  rw [show d.shift l z - z = l.2 * d.τ + l.1 by unfold Data.shift; ring]
  exact UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair ⟨d.τ,d.hτ⟩ _ _

/-- Two points with the same elliptic image differ by a lattice translation. -/
theorem exists_shift {z w : ℂ} (e : d.proj z = d.proj w) : ∃ l, d.shift l z = w := by
  obtain ⟨m,n,h⟩ := PeriodPair.mem_lattice.mp (d.lattice.orbitRelQuotient_mk_eq_mk_iff.mp e.symm)
  rw [UpperHalfPlane.periodPair_ω₁,UpperHalfPlane.periodPair_ω₂] at h
  change m * d.τ + (n : ℂ) * 1 = w - z at h
  refine ⟨(n,m),?_⟩
  change z + (n : ℂ) + m * d.τ = w
  linear_combination h

theorem shift_injective (z : ℂ) : Function.Injective (fun l ↦ d.shift l z) := by
  rintro ⟨a,b⟩ ⟨c,e⟩ h
  change z + (a : ℂ) + b * d.τ = z + (c : ℂ) + e * d.τ at h
  have hi := congrArg Complex.im h
  simp at hi
  have hb : b = e := by
    exact hi.resolve_right d.hτ.ne'
  subst e
  have ha : a = c := by exact_mod_cast add_left_cancel (add_right_cancel h)
  subst c
  rfl

end FormalNeighborhoods.Quotient
