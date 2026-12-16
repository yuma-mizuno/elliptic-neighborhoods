module

public import FormalNeighborhoods.Analytic.Lift
public import FormalNeighborhoods.Cylinder.Deck.Action

/-! Boundary-preserving maps lift to the formal plane over the identity on the axis. -/

public section
noncomputable section

namespace FormalNeighborhoods

open CategoryTheory AlgebraicGeometry TauCeti Filter Topology CylinderCover
open scoped Manifold ContDiff

private theorem exists_stage_lift {U V W : Space} (f : U ⟶ W) (q : V ⟶ W)
    {b : U.obj.left → V.obj.left} (hb : Continuous b)
    (he : ∀ x, q.hom.left.base (b x) = f.hom.left.base x)
    (hq : ∀ y, IsIso (q.hom.left.stalkMap y)) :
    ∃ g : U ⟶ V, g ≫ q = f ∧ ∀ x, g.hom.left.base x = b x := by
  let e (x : U.obj.left) := RingEquiv.ofBijective (pull q.hom.left (he x)) (by
    let := hq (b x)
    exact pull_bijective q.hom.left (he x))
  let F (x : U.obj.left) := (pull f.hom.left (x := x) rfl).comp (e x).symm.toRingHom
  have hF (x : U.obj.left) (v : R W.obj.left (f.hom.left.base x)) :
      F x (pull q.hom.left (he x) v) = pull f.hom.left (x := x) rfl v := by
    change pull f.hom.left (x := x) rfl ((e x).symm ((e x) v)) = _
    rw [RingEquiv.symm_apply_apply]
  have hLocal (x : U.obj.left) : IsLocalHom (F x) := by
    let := pull_local f.hom.left (x := x) rfl
    refine ⟨fun v hv ↦ ?_⟩
    have h := (isUnit_map_iff (pull f.hom.left (x := x) rfl) ((e x).symm v)).mp hv
    simpa using h.map (e x).toRingHom
  have hConst (x : U.obj.left) (c : ℂ) : F x (constAt V (b x) c) = constAt U x c := by
    rw [← pull_const q (he x) c, hF, pull_const]
  have hReg (x : U.obj.left) (s : Family V.obj.left b) (hs : RegularAt V.obj.left s x) :
      RegularAt U.obj.left (p := id) (fun u ↦ F u (s u)) x := by
    let t (u : U.obj.left) := (e u).symm (s u)
    have ht : RegularAt W.obj.left (p := f.hom.left.base) t x := by
      apply regular_reflect hb.continuousAt f.hom.left.base.hom.continuous.continuousAt
        (fun u ↦ pull q.hom.left (he u))
      · exact fun v hv ↦ hv.pullback q.hom.left he
      · exact Eventually.of_forall fun u ↦ (e u).injective
      · apply hs.congr
        exact Eventually.of_forall fun u ↦ ((e u).apply_symm_apply (s u)).symm
    exact ht.pullback f.hom.left (fun _ ↦ rfl)
  obtain ⟨g, hgb, hg⟩ := exists_analytic_map_of_stalk_family hb F hLocal hConst hReg
  refine ⟨g, ?_, hgb⟩
  apply Quotient.cas_ext
  apply LocallyRingedSpace.Hom.ext_of_base_pull
    (fun x ↦ (congrArg q.hom.left.base (hgb x)).trans (he x))
  intro x
  change pull (g.hom.left ≫ q.hom.left) _ = pull f.hom.left (x := x) rfl
  rw [← pull_comp _ _ (hgb x) (he x), hg]
  exact RingHom.ext (hF x)

private theorem exists_boundary_lift {d : Data} {Y Y' : Diagram}
    (P : Cylinder d Y) (Q : Cylinder d Y') (f : Y ⟶ Y')
    (he : P.e.hom ≫ f.app 0 = Q.e.hom) :
    ∃ L : formalPlane ⟶ formalPlane, L ≫ Q.p = P.p ≫ f ∧
      ∀ m x, (component L m).base x = x := by
  have h0 (x : stage formalPlane 0) :
      (component Q.p 0).base x = (component (P.p ≫ f) 0).base x := by
    change (component Q.p 0).base x =
      (component f 0).base ((component P.p 0).base x)
    rw [P.boundary, Q.boundary]
    exact (congrArg (fun u ↦ u.hom.left.base (ULift.up (d.proj x.down.val.1))) he).symm
  have hb (m : ℕ) (x : stage formalPlane m) :
      (component Q.p m).base x = (component (P.p ≫ f) m).base x := by
    let y := (Quotient.axis 0).symm (Quotient.axis m x)
    have hy : point formalPlane y m = x :=
      (Quotient.axis m).injective
        ((Quotient.axis_natural (homOfLE (Nat.zero_le m)) y).trans
          ((Quotient.axis 0).apply_symm_apply _))
    rw [← hy, point_natural, point_natural, h0]
  choose g hg hgBase using fun m ↦
    exists_stage_lift ((P.p ≫ f).app m) (Q.p.app m) continuous_id (hb m) (Q.localIso m).2
  have hNat {i j : ℕ} (u : i ⟶ j) : formalPlane.map u ≫ g j = g i ≫ formalPlane.map u := by
    apply analytic_lift_unique (Q.localIso j).2
    · rw [Category.assoc, hg, Category.assoc, Q.p.naturality, ← Category.assoc, hg]
      exact (P.p ≫ f).naturality u
    · intro x
      change (g j).hom.left.base ((formalPlane.map u).hom.left.base x) =
        (formalPlane.map u).hom.left.base ((g i).hom.left.base x)
      rw [hgBase, hgBase]
      rfl
  exact ⟨⟨g, fun _ _ u ↦ hNat u⟩, NatTrans.ext (funext hg), hgBase⟩

/-- Every isomorphism preserving the marked boundary lifts over the identity on the plane axis. -/
theorem Cylinder.lift_boundary_iso {d : Data} {Y Y' : Diagram}
    (P : Cylinder d Y) (Q : Cylinder d Y') (f : Y ≅ Y')
    (he : P.e.hom ≫ f.hom.app 0 = Q.e.hom) :
    ∃ L : formalPlane ≅ formalPlane, P.p ≫ f.hom = L.hom ≫ Q.p ∧
      ∀ x, (L.hom.app 0).hom.left.base x = x := by
  have he' : Q.e.hom ≫ f.inv.app 0 = P.e.hom := by
    rw [← he, Category.assoc]
    have e := NatTrans.congr_app f.hom_inv_id 0
    change f.hom.app 0 ≫ f.inv.app 0 = 𝟙 _ at e
    rw [e, Category.comp_id]
  obtain ⟨L, hL, hLb⟩ := exists_boundary_lift P Q f.hom he
  obtain ⟨K, hK, hKb⟩ := exists_boundary_lift Q P f.inv he'
  have hLK : L ≫ K = 𝟙 formalPlane := by
    apply P.lift_unique
    · intro m x
      change ((component K m).base ((component L m).base x)).down.val.1 = x.down.val.1
      rw [hKb, hLb]
    · rw [Category.assoc, hK, ← Category.assoc, hL, Category.assoc, f.hom_inv_id,
        Category.comp_id, Category.id_comp]
  have hKL : K ≫ L = 𝟙 formalPlane := by
    apply Q.lift_unique
    · intro m x
      change ((component L m).base ((component K m).base x)).down.val.1 = x.down.val.1
      rw [hLb, hKb]
    · rw [Category.assoc, hL, ← Category.assoc, hK, Category.assoc, f.inv_hom_id,
        Category.comp_id, Category.id_comp]
  exact ⟨⟨L, K, hLK, hKL⟩, hL.symm, hLb 0⟩

end FormalNeighborhoods
