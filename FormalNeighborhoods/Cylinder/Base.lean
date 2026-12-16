module

public import FormalNeighborhoods.Cylinder.LocalFrame
public import FormalNeighborhoods.Cylinder.Punctured
public import FormalNeighborhoods.Quotient.Elliptic

/-!
# The punctured cylinder over the elliptic boundary

The width-one exponential identifies the first-period quotient with the punctured plane. The
boundary map and its maps on analytic stalks express a local section's value in this
multiplicative coordinate.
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

/-- The map to the elliptic curve in the multiplicative coordinate of the first-period quotient. -/
def torus (d : Data) (w : ℂ) : d.E := d.proj (invQParam 1 w)

theorem torus_q (d : Data) (z : ℂ) : torus d (q z) = d.proj z := by
  obtain ⟨m,hm⟩ := qParam_left_inv_mod_period (h := 1) one_ne_zero z
  unfold torus q
  rw [hm]
  simpa [Data.shift] using Quotient.proj_shift d (m,0) z

theorem exists_log {w : ℂ} (hw : w ≠ 0) : ∃ f : ℂ → ℂ, DifferentiableAt ℂ f w ∧
    ∀ᶠ u in 𝓝 w, q (f u) = u := by
  obtain ⟨i,hi⟩ : ∃ i, w ∈ cut i := by
    rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hw with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  exact ⟨_,branch_hol i hi,((cut_open i).eventually_mem hi).mono fun _ h ↦ q_branch i h⟩

theorem torus_cont (d : Data) {w : ℂ} (hw : w ≠ 0) : ContinuousAt (torus d) w := by
  obtain ⟨f,hf,he⟩ := exists_log hw
  apply ((Quotient.proj_local d).isLocalHomeomorph.continuous.continuousAt.comp hf.continuousAt).congr
  filter_upwards [he] with u hu
  exact (torus_q d (f u)).symm.trans (congrArg (torus d) hu)

theorem q_open : IsOpenMap q := by
  have he : q = Complex.exp ∘ (fun z ↦ (2 * Real.pi * Complex.I) * z) := by
    funext z; simp [q,qParam]
  rw [he]
  exact Complex.isOpenMap_exp.comp (isOpenMap_smul₀ (α := ℂ) Complex.two_pi_I_ne_zero)

variable (e : Quotient.elliptic d ≅ D.obj 0)

/-- The point of the reduced thickening corresponding to the multiplicative coordinate. -/
def base (w : ℂ) : stage D 0 := e.hom.hom.left.base (ULift.up (torus d w))

theorem base_cont {w : ℂ} (hw : w ≠ 0) : ContinuousAt (base e) w :=
  e.hom.hom.left.base.hom.continuous.continuousAt.comp
    (continuous_uliftUp.continuousAt.comp (torus_cont d hw))

/-- The map of locally ringed spaces from the elliptic curve to the reduced boundary determined by
the marking. -/
def baseMap : (Quotient.elliptic d).obj.left ⟶ stage D 0 :=
  e.hom.hom.left ≫ arrow D (Nat.zero_le 0)

/-- The chosen elliptic marking identifies the underlying locally ringed spaces. -/
instance baseMap_iso : IsIso (baseMap e) := by
  have he : IsIso e.hom.hom.left := (Over.forget _).map_isIso _
  have hid : arrow D (Nat.zero_le 0) = 𝟙 _ :=
    congrArg (fun u ↦ u.hom.left) (D.map_id 0)
  rw [baseMap,hid,Category.comp_id]
  exact he

/-- The holomorphic stalk of the elliptic curve at the point `x`. -/
abbrev torusRing (x : d.E) := (holomorphicStructureSheaf 𝓘(ℂ) d.E).presheaf.stalk x

/-- The identification of the reduced stalk with the corresponding holomorphic stalk of the elliptic
curve. -/
def onCurve (w : ℂ) : Fiber D (base e w) 0 ≃+* torusRing (d := d) (torus d w) :=
  letI := IsOpenImmersion.stalk_iso (baseMap e) (ULift.up (torus d w))
  ((asIso ((baseMap e).stalkMap (ULift.up (torus d w)))).commRingCatIsoToRingEquiv).trans
    ((locallyRingedSpace 𝓘(ℂ) d.E).uliftStalkRingEquiv _)

/-- The evaluation of a reduced stalk element at its boundary point. -/
def value (w : ℂ) : Fiber D (base e w) 0 →+* ℂ :=
  (holomorphicStructureSheaf.eval 𝓘(ℂ) d.E (torus d w)).comp (onCurve e w).toRingHom

theorem value_unit (w : ℂ) (a : Fiber D (base e w) 0) :
    IsUnit a ↔ value e w a ≠ 0 :=
  (isUnit_map_iff (onCurve e w) a).symm.trans (isUnit_stalk_iff 𝓘(ℂ) d.E _)

theorem curve_reg {w : ℂ} {s : Sections D (base e) 0} (hs : Reg D (base e) 0 s w) :
    RegularAt (locallyRingedSpace 𝓘(ℂ) d.E) (p := torus d) (fun u ↦ onCurve e u (s u)) w := by
  have h := hs.pullback (X := (Quotient.elliptic d).obj.left) (p := fun u ↦ ULift.up (torus d u)) (baseMap e) (fun _ ↦ rfl)
  obtain ⟨U,v,hv⟩ := h
  refine ⟨((locallyRingedSpace 𝓘(ℂ) d.E).uliftOpensEquiv.{0}).functor.obj U,v.down,?_⟩
  filter_upwards [hv] with u hu
  obtain ⟨hm,he⟩ := hu
  exact ⟨hm,(uliftStalkRingEquiv_germ (locallyRingedSpace 𝓘(ℂ) d.E) U _ hm v).symm.trans
    (congrArg ((locallyRingedSpace 𝓘(ℂ) d.E).uliftStalkRingEquiv _) he)⟩

end FormalNeighborhoods.CylinderCover
