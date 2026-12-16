module

public import FormalNeighborhoods.Cylinder.Defs
public import FormalNeighborhoods.Analytic.Boundary.Basic

/-! Equivariant isomorphisms descend along cylinder presentations. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries CategoryTheory TauCeti
open scoped Manifold ContDiff
variable {d : Data} {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}


namespace Cylinder

theorem cancel (P : Cylinder d Y) {T : ℕ ⥤ ComplexAnalyticSpace.{0}} {u v : Y ⟶ T}
    (h : P.p ≫ u = P.p ≫ v) : u = v :=
  (P.descent T (P.p ≫ v) (by rw [← Category.assoc, P.invariant.1])
    (by rw [← Category.assoc, P.invariant.2])).unique h rfl

/-- Inverse coordinate maps intertwining the two deck actions descend to an isomorphism of the
quotient towers. -/
theorem descend_iso {d' : Data} (P : Cylinder d Y) (Q : Cylinder d' Y')
    (L : formalPlane ≅ formalPlane)
    (ea : P.a.hom ≫ L.hom = L.hom ≫ Q.a.hom)
    (eb : P.b.hom ≫ L.hom = L.hom ≫ Q.b.hom) :
    ∃! f : Y ≅ Y', P.p ≫ f.hom = L.hom ≫ Q.p := by
  obtain ⟨f,hf,_⟩ := P.descent Y' (L.hom ≫ Q.p)
    (by rw [← Category.assoc, ea, Category.assoc, Q.invariant.1])
    (by rw [← Category.assoc, eb, Category.assoc, Q.invariant.2])
  have ea' : Q.a.hom ≫ L.inv = L.inv ≫ P.a.hom := by
    apply (cancel_mono L.hom).mp
    simp [ea]
  have eb' : Q.b.hom ≫ L.inv = L.inv ≫ P.b.hom := by
    apply (cancel_mono L.hom).mp
    simp [eb]
  obtain ⟨g,hg,_⟩ := Q.descent Y (L.inv ≫ P.p)
    (by rw [← Category.assoc, ea', Category.assoc, P.invariant.1])
    (by rw [← Category.assoc, eb', Category.assoc, P.invariant.2])
  have hfg : f ≫ g = 𝟙 _ := P.cancel (by rw [← Category.assoc, hf, Category.assoc, hg]; simp)
  have hgf : g ≫ f = 𝟙 _ := Q.cancel (by rw [← Category.assoc, hg, Category.assoc, hf]; simp)
  exact ⟨⟨f,g,hfg,hgf⟩,hf,fun _ e ↦ Iso.ext (P.cancel (e.trans hf.symm))⟩

theorem proj_base {Z V : Series} {L : formalPlane ⟶ formalPlane}
    (hL : HasCoordinates L Z V) (x : (formalPlane.obj 0).obj.left) :
    ((L.app 0).hom.left.base x).down.val.1 = coeff 0 Z x.down.val.1 := by
  obtain ⟨hf,he,eq⟩ := hL 0
  erw [eq, closedAnalyticSubspace.mapOver_left, AlgebraicGeometry.LocallyRingedSpace.uliftMap_base_apply, closedAnalyticSubspace.map_base_apply]
  change polynomialAt 0 Z x.down.val = _
  simp [polynomialAt]

theorem boundary_descend (P : Cylinder d Y) (Q : Cylinder d Y') {f : Y ≅ Y'}
    {Z V : Series} {L : formalPlane ≅ formalPlane}
    (hL : HasCoordinates L.hom Z V) (hz : coeff 0 Z = id) (e : P.p ≫ f.hom = L.hom ≫ Q.p) :
    P.e.hom ≫ f.hom.app 0 = Q.e.hom := by
  apply (cancel_mono Q.e.inv).mp
  rw [Q.e.hom_inv_id]
  apply Analytic.boundary_end_id
  intro y
  obtain ⟨z,hz'⟩ : ∃ z, d.proj z = y.down := Quotient.exists_rep y.down
  let x : (formalPlane.obj 0).obj.left := ULift.up
    (⟨(z,0),(Analytic.on_axis 0 _).mpr rfl⟩ : closedAnalyticSubspace.zeroLocus (axisIdeal 0))
  have ep : (P.p.app 0).hom.left.base x = P.e.hom.hom.left.base y := by
    rw [P.boundary]
    exact congrArg (fun w ↦ P.e.hom.hom.left.base (ULift.up w)) hz'
  have eq : (Q.p.app 0).hom.left.base ((L.hom.app 0).hom.left.base x) = Q.e.hom.hom.left.base y := by
    rw [Q.boundary, proj_base hL, hz]
    exact congrArg (fun w ↦ Q.e.hom.hom.left.base (ULift.up w)) hz'
  have ec : (f.hom.app 0).hom.left.base ((P.p.app 0).hom.left.base x) =
      (Q.p.app 0).hom.left.base ((L.hom.app 0).hom.left.base x) :=
    congrArg (fun u : formalPlane ⟶ Y' ↦ (u.app 0).hom.left.base x) e
  rw [ep,eq] at ec
  change Q.e.inv.hom.left.base ((f.hom.app 0).hom.left.base (P.e.hom.hom.left.base y)) = y
  rw [ec]
  exact congrArg (fun u ↦ u.hom.left.base y) Q.e.hom_inv_id

end Cylinder
end FormalNeighborhoods
