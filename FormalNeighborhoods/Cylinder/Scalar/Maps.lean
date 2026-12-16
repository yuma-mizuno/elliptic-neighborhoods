module

public import FormalNeighborhoods.Cylinder.Constants

/-!
# Marked local models and complex scalars

A marked stalk model is compatible with the complex constants at every order. The formal-plane
model and its transfers to open charts give marked models for all boundary points.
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


open closedAnalyticSubspace

theorem embed_const (m : ℕ) {x : stage formalPlane m} {z : ℂ}
    (h : (embed m).base x = (z,(0:ℂ))) (c : ℂ) :
    pull (embed m) h (algebraMap ℂ (O z) c) = constAt (formalPlane.obj m) x c := by
  let v : Scalars ⟶ Γ.obj (op (stage formalPlane m)) :=
    CommRingCat.ofHom (constRingHom (axisIdeal m)).ulift ≫
      ((closedAnalyticSubspace (axisIdeal m)).uliftΓIso.{0}).inv
  have he : globals (formalPlane.obj m) = v := globals_unique _ v rfl
  change pull (embed m) h (ambient.presheaf.germ ⊤ (z,0) trivial
    (algebraMap ℂ (Analytic.AxisHol.obj (op ⊤)) c)) = _
  erw [pull_germ (embed m) h, constAt, he,CommRingCat.comp_apply,uliftΓIso_inv_apply]
  apply congrArg (fun u ↦ (stage formalPlane m).presheaf.germ ⊤ x trivial u)
  unfold embed
  erw [LocallyRingedSpace.comp_c_app,CommRingCat.comp_apply,ι_c_app]
  exact congrArg ULift.up (constRingHom_apply (axisIdeal m) c).symm

theorem value_const (e : Quotient.elliptic d ≅ D.obj 0) (w : ℂ) (c : ℂ) :
    value e w (scalarAt D (base e w) 0 c) = c := by
  let x := ULift.up (torus d w)
  let f := e.hom ≫ D.map (homOfLE (Nat.zero_le 0))
  have he := pull_const f (x := x) (y := point D (base e w) 0) rfl c
  have hc : globals (Quotient.elliptic d) = Analytic.constantSection d.E :=
    globals_unique _ _ rfl
  change Analytic.atPoint (torus d w)
    (pull f.hom.left (x := x) (y := point D (base e w) 0) rfl (constAt _ _ c)) = _
  rw [he]
  unfold constAt
  erw [hc]
  exact Analytic.atPoint_const _ _

/-- A local stalk model whose quotient maps preserve the chosen complex constants. -/
structure MarkedModel (D : Diagram) (x : stage D 0) (z : ℂ) extends Model D x z where
  const : ∀ m c, proj m (algebraMap ℂ (O z) c) = scalarAt D x m c

/-- The standard axis stalk model together with its compatibility with complex constants. -/
def axisMarked (x : stage formalPlane 0) : MarkedModel formalPlane x (Quotient.axis 0 x) where
  toModel := axisModel x
  const m c := embed_const m _ c

/-- The marked stalk model induced by a local chart into the formal plane. -/
def markedModel {U : Diagram} (f : U ⟶ D) (g : U ⟶ formalPlane)
    (hf : ∀ m, IsOpenImmersion (component f m)) (hg : ∀ m, IsOpenImmersion (component g m))
    (y : stage U 0) :
    MarkedModel D ((component f 0).base y) (Quotient.axis 0 ((component g 0).base y)) where
  toModel := Model.back f hf (Model.along (x := y) g hg (axisModel ((component g 0).base y)))
  const m c := by
    let r := RingEquiv.ofBijective (localPull f y m) (localPull_bijective _ _ _ (hf m))
    apply r.injective
    change r (r.symm (localPull g y m ((axisMarked _).proj m _))) = localPull f y m _
    rw [RingEquiv.apply_symm_apply,MarkedModel.const,localPull_const,localPull_const]

/-- Each boundary point of a smooth formal surface has a marked local stalk model. -/
theorem exists_marked (hD : IsSmoothFormalSurface D) (x : stage D 0) :
    ∃ z, Nonempty (MarkedModel D x z) := by
  obtain ⟨U,f,g,⟨y,rfl⟩,h⟩ := hD.2 x
  exact ⟨_,⟨markedModel f g (fun m ↦ (h m).2.1) (fun m ↦ (h m).2.2) y⟩⟩

end FormalNeighborhoods.CylinderCover
