module

public import TauCeti.Geometry.ComplexAnalyticSpace.OpenSubspace

public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
public import Mathlib.Topology.Sheaves.Functors

/-! Sectionwise invariants of a family of endomorphisms of a sheaf of rings. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Quotient
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology
open PresheafedSpace.Hom
variable {X Y Z : LocallyRingedSpace.{0}} {B : TopCat.{0}}


/-- Integral pairs indexing the two generators of the period lattice. -/
abbrev Lattice := ℤ × ℤ
namespace Fixed
variable {S : B.Sheaf CommRingCat.{0}} (g : Lattice → (S.obj ⟶ S.obj))

/-- The ring of sections fixed by all lattice elements on the selected open set. -/
def ring (U : (Opens B)ᵒᵖ) : Subring (S.obj.obj U) where
  carrier := {x | ∀ l, (g l).app U x = x}
  zero_mem' l := map_zero _
  one_mem' l := map_one _
  add_mem' hx hy l := by rw [map_add,hx l,hy l]
  mul_mem' hx hy l := by rw [map_mul,hx l,hy l]
  neg_mem' hx l := by rw [map_neg,hx l]

/-- Restriction of a section invariant under all lattice elements. -/
def restrict {U V : (Opens B)ᵒᵖ} (i : U ⟶ V) :
    CommRingCat.of (ring g U) ⟶ CommRingCat.of (ring g V) :=
  CommRingCat.ofHom (((S.obj.map i).hom.comp (ring g U).subtype).codRestrict (ring g V) (by
    intro x l
    have e := ConcreteCategory.congr_hom ((g l).naturality i) x.val
    rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,x.property l] at e
    exact e))

/-- The presheaf of invariant sections for the given lattice operators. -/
def presheaf : B.Presheaf CommRingCat.{0} where
  obj U := CommRingCat.of (ring g U)
  map i := restrict g i
  map_id U := by
    apply CommRingCat.hom_ext
    ext x
    exact ConcreteCategory.congr_hom (S.obj.map_id U) x.val
  map_comp i j := by
    apply CommRingCat.hom_ext
    ext x
    exact ConcreteCategory.congr_hom (S.obj.map_comp i j) x.val

/-- The natural inclusion of invariant sections into the original presheaf. -/
def inclusion : presheaf g ⟶ S.obj where
  app U := CommRingCat.ofHom (ring g U).subtype
  naturality _ _ _ := by apply CommRingCat.hom_ext; ext x; rfl

theorem isSheaf : (presheaf g).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U sf hc
  let f (i : ι) := (inclusion g).app _ (sf i)
  have he : TopCat.Presheaf.IsCompatible S.obj U f := by
    intro i j
    exact congrArg ((inclusion g).app (op (U i ⊓ U j))) (hc i j)
  obtain ⟨x,hx,hu⟩ := S.existsUnique_gluing U f he
  have hh : x ∈ ring g (op (iSup U)) := by
    intro l
    apply S.eq_of_locally_eq U
    intro i
    have e := ConcreteCategory.congr_hom ((g l).naturality (Opens.leISup U i).op) x
    rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,hx i] at e
    rw [hx i]
    exact e.symm.trans ((sf i).property l)
  refine ⟨⟨x,hh⟩,fun i ↦ Subtype.ext (hx i),?_⟩
  intro y hy
  apply Subtype.ext
  exact hu y.val (fun i ↦ congrArg ((inclusion g).app (op (U i))) (hy i))

/-- The sheaf whose sections are the invariant sections of the original sheaf. -/
def sheaf : B.Sheaf CommRingCat.{0} := ⟨presheaf g,isSheaf g⟩

end Fixed
end FormalNeighborhoods.Quotient
