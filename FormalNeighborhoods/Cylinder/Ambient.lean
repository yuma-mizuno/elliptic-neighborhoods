module

public import FormalNeighborhoods.Cylinder.Tower.Basic

/-!
# Ambient embeddings of the formal plane

Each formal-plane stage maps to the analytic ambient plane. These embeddings agree with the
successive inclusions and give a common source of ambient germs at every stage.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff


variable {D E F : Diagram} {i j k : ℕ}

open LocallyRingedSpace closedAnalyticSubspace holomorphicStructureSheaf

/-- The projection from the universe-lifted locally ringed space to its original presheafed space.
-/
def lowerPS (X : LocallyRingedSpace.{0}) :
    X.ulift.{0}.toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := TopCat.ofHom ⟨ULift.down,continuous_uliftDown⟩
  c :=
    { app U := CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom :
        X.presheaf.obj U →+* ULift.{0} (X.presheaf.obj U))
      naturality _ _ _ := by apply CommRingCat.hom_ext; ext u; rfl }

theorem lower_stalk (X : LocallyRingedSpace.{0}) (x : X) :
    (lowerPS X).stalkMap (ULift.up x) =
    CommRingCat.ofHom (uliftStalkRingEquiv.{0} X x).symm.toRingHom := by
  apply CommRingCat.hom_ext
  ext s
  obtain ⟨U,hx,u,rfl⟩ := X.presheaf.exists_germ_eq s
  apply (uliftStalkRingEquiv.{0} X x).injective
  refine (congrArg (uliftStalkRingEquiv.{0} X x)
    (PresheafedSpace.stalkMap_germ_apply (lowerPS X) U (ULift.up x) hx u)).trans ?_
  exact (uliftStalkRingEquiv_germ X _ x _ _).trans
    ((uliftStalkRingEquiv.{0} X x).apply_symm_apply _).symm

/-- The locally ringed space map forgetting the universe lift. -/
def lower (X : LocallyRingedSpace.{0}) : X.ulift.{0} ⟶ X where
  toHom := lowerPS X
  prop x := by
    obtain ⟨x⟩ := x
    rw [lower_stalk]
    have := (ulift.{0} X).isLocalRing (ULift.up x)
    exact IsLocalHom.of_surjective _ (uliftStalkRingEquiv.{0} X x).symm.surjective

theorem lower_natural (f : X ⟶ Y) : uliftMap.{0} f ≫ lower Y = lower X ≫ f := by
  rfl

/-- The complex analytic plane containing the finite thickenings of the axis. -/
abbrev ambient := locallyRingedSpace 𝓘(ℂ, Plane) Plane

/-- The ambient inclusion of the given formal-plane stage. -/
def embed (m : ℕ) : stage formalPlane m ⟶ ambient :=
  lower (closedAnalyticSubspace (axisIdeal m)) ≫ ι (axisIdeal m)

theorem embed_base (m : ℕ) (x : stage formalPlane m) :
    (embed m).base x = ((Quotient.axis m) x, (0 : ℂ)) :=
  (ι_base_apply _ x.down).trans (Prod.ext rfl ((Analytic.on_axis m _).mp x.down.property))

theorem embed_succ (m : ℕ) :
    arrow formalPlane (Nat.le_succ m) ≫ embed (m+1) = embed m := by
  have hle : axisIdeal (m+1) ≤ axisIdeal m :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.le_succ (m+1)))
  have hi : (formalPlane.map (homOfLE (Nat.le_succ m))).hom = closedAnalyticSubspace.inclusion hle := by
    unfold formalPlane
    rw [Functor.ofSequence_map_homOfLE_succ]
    rfl
  unfold arrow embed
  erw [hi,inclusion_left,← Category.assoc,lower_natural,Category.assoc,map_comp_ι,
    locallyRingedSpaceHom_id,Category.comp_id]

theorem embed_natural {m n : ℕ} (h : m ≤ n) : arrow formalPlane h ≫ embed n = embed m := by
  induction n,h using Nat.le_induction with
  | base =>
    have e : arrow formalPlane (le_refl m) = 𝟙 _ :=
      congrArg (fun f ↦ f.hom.left) (formalPlane.map_id m)
    rw [e,Category.id_comp]
  | succ n h ih =>
    rw [← arrow_trans formalPlane h (Nat.le_succ n),Category.assoc,embed_succ,ih]

end FormalNeighborhoods.CylinderCover
