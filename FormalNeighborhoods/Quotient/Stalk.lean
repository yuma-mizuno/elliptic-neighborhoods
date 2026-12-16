module

public import FormalNeighborhoods.Quotient.Sheets

/-!
# Local rings of the lattice quotient

Restriction to a single sheet identifies the germs of invariant sections with the upstairs
germs. This supplies the locally ringed quotient and its stalkwise isomorphic projection.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Quotient
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology
open PresheafedSpace.Hom
variable {X Y Z : LocallyRingedSpace.{0}} {B : TopCat.{0}}


namespace Presentation
variable (P : Presentation X B)

theorem image_ext {W : Opens X} (s t : P.space.presheaf.obj (op (P.image W)))
    (e : X.presheaf.map (homOfLE (P.le_upstairs_image W)).op s.val =
      X.presheaf.map (homOfLE (P.le_upstairs_image W)).op t.val) : s = t := by
  apply Subtype.ext
  apply P.sheets_ext W
  intro l
  rw [P.fixed_restrict W s, P.fixed_restrict W t,e]

private theorem map_twice {W U V : Opens X} (k : W ⟶ U) (l : U ⟶ V) (i : W ⟶ V)
    (a : X.presheaf.obj (op V)) :
    X.presheaf.map k.op (X.presheaf.map l.op a) = X.presheaf.map i.op a := by
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

theorem stalk_injective (x : X) : Function.Injective (P.proj.stalkMap x) := by
  intro s t e
  obtain ⟨U,hx,a,rfl⟩ := P.space.presheaf.exists_germ_eq s
  obtain ⟨V,hy,b,rfl⟩ := P.space.presheaf.exists_germ_eq t
  rw [PresheafedSpace.stalkMap_germ_apply P.proj U x hx,
    PresheafedSpace.stalkMap_germ_apply P.proj V x hy] at e
  obtain ⟨W,hw,i,j,hij⟩ := X.presheaf.germ_eq x hx hy _ _ e
  let k := homOfLE (P.image_le (W := W) (U := U) i.le)
  let r := homOfLE (P.image_le (W := W) (U := V) j.le)
  have he : P.space.presheaf.map k.op a = P.space.presheaf.map r.op b := by
    apply P.image_ext (W := W)
    change X.presheaf.map _ (X.presheaf.map ((Opens.map P.q).map k).op a.val) =
      X.presheaf.map _ (X.presheaf.map ((Opens.map P.q).map r).op b.val)
    exact (map_twice (homOfLE (P.le_upstairs_image W)) ((Opens.map P.q).map k) i a.val).trans
      (hij.trans (map_twice (homOfLE (P.le_upstairs_image W)) ((Opens.map P.q).map r) j b.val).symm)
  have hm : P.q x ∈ P.image W := ⟨x,hw,rfl⟩
  exact (P.space.presheaf.germ_res_apply k _ hm a).symm.trans
    ((congrArg (P.space.presheaf.germ _ _ hm) he).trans (P.space.presheaf.germ_res_apply r _ hm b))

theorem stalk_surjective (x : X) : Function.Surjective (P.proj.stalkMap x) := by
  intro s
  obtain ⟨U,hx,a,rfl⟩ := X.presheaf.exists_germ_eq s
  obtain ⟨T,ht,hxt,hq⟩ := P.localHomeo.isLocallyInjective x
  let W : Opens X := U ⊓ ⟨T,ht⟩
  let i : W ⟶ U := homOfLE inf_le_left
  have hw : x ∈ W := ⟨hx,hxt⟩
  have hi : Set.InjOn P.q W := hq.mono (show (W : Set X) ⊆ T from fun _ h ↦ h.2)
  obtain ⟨b,hb⟩ := (P.bijective hi).2 (X.presheaf.map i.op a)
  have hm : P.q x ∈ P.image W := ⟨x,hw,rfl⟩
  refine ⟨P.space.presheaf.germ _ _ hm b,?_⟩
  refine (PresheafedSpace.stalkMap_germ_apply P.proj (P.image W) x hm b).trans ?_
  have hb' := (ConcreteCategory.congr_hom (appLE_def P.proj _ W (P.le_upstairs_image W)).symm b).trans hb
  exact (X.presheaf.germ_res_apply (homOfLE (P.le_upstairs_image W)) x hw _).symm.trans
    ((congrArg (X.presheaf.germ W x hw) hb').trans (X.presheaf.germ_res_apply i x hw a))

/-- Before passing to locally ringed spaces, the invariant presheaf projection induces isomorphisms
on stalks. -/
instance stalk_iso (x : X) : IsIso (P.proj.stalkMap x) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr ⟨P.stalk_injective x, P.stalk_surjective x⟩

/-- The locally ringed space of invariant germs on the topological quotient. -/
def quotient : LocallyRingedSpace.{0} where
  toSheafedSpace := P.space
  isLocalRing y := by
    obtain ⟨x,rfl⟩ := P.onto y
    have := X.isLocalRing x
    exact (RingEquiv.ofBijective (P.proj.stalkMap x).hom
      ⟨P.stalk_injective x, P.stalk_surjective x⟩).symm.isLocalRing

/-- The projection from the original locally ringed space to the lattice quotient. -/
def π : X ⟶ P.quotient where
  toHom := P.proj
  prop x := by
    have := P.quotient.isLocalRing (P.q x)
    exact IsLocalHom.of_surjective _ (P.stalk_surjective x)

/-- The projection to the invariant locally ringed quotient is an epimorphism. -/
instance π_epi : Epi P.π :=
  LocallyRingedSpace.epi_of_base_surjective_of_c_app_mono P.π P.onto fun _ ↦
    ConcreteCategory.mono_of_injective _ fun _ _ e ↦ Subtype.ext e

theorem π_invariant (l : Lattice) : P.act l ≫ P.π = P.π :=
  LocallyRingedSpace.Hom.ext' (P.proj_invariant l)

/-- The quotient projection is an isomorphism on the stalk at every point. -/
instance π_stalk (x : X) : IsIso (P.π.stalkMap x) := P.stalk_iso x

end Presentation
end FormalNeighborhoods.Quotient
