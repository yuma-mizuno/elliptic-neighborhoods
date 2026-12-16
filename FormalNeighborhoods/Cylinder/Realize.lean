module

public import FormalNeighborhoods.Cylinder.Constants

/-! # Realization of regular stalk maps as analytic morphisms -/
public section
noncomputable section

namespace FormalNeighborhoods.CylinderCover

open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry TauCeti

private theorem gluing_of_regular_family (X : LocallyRingedSpace.{0}) (W : Opens X)
    (s : Family X (id : X → X)) (hs : ∀ x ∈ W, RegularAt X s x) :
    ∃ v : X.presheaf.obj (op W), ∀ (x : X) (hx : x ∈ W), X.presheaf.germ W x hx v = s x := by
  classical
  have hex (x : W) : ∃ U : Opens X, x.val ∈ U ∧ U ≤ W ∧
      ∃ v : X.presheaf.obj (op U), ∀ (y : X) (hy : y ∈ U), X.presheaf.germ U y hy v = s y := by
    obtain ⟨O,u,hu⟩ := hs x.val x.property
    obtain ⟨T, hTs, hTo, hTx⟩ := mem_nhds_iff.mp hu
    let V : Opens X := (⟨T,hTo⟩ : Opens X) ⊓ O ⊓ W
    obtain ⟨hxO, _⟩ := hTs hTx
    let i : V ⟶ O := homOfLE (inf_le_left.trans inf_le_right)
    refine ⟨V, ⟨⟨hTx,hxO⟩,x.property⟩, inf_le_right, X.presheaf.map i.op u, fun y hy ↦ ?_⟩
    obtain ⟨hyO, he⟩ := hTs hy.1.1
    exact (X.presheaf.germ_res_apply i y hy u).trans he
  choose U hx hW u hu using hex
  have hCover : W ≤ iSup U := by
    intro x h
    exact (le_iSup U (⟨x,h⟩ : W)) (hx ⟨x,h⟩)
  have hc : TopCat.Presheaf.IsCompatible X.presheaf U u := by
    intro i j
    apply TopCat.Presheaf.section_ext X.sheaf (U i ⊓ U j)
    intro x hx'
    change (X.presheaf.germ (U i ⊓ U j) x hx')
        (X.presheaf.map (homOfLE inf_le_left : U i ⊓ U j ⟶ U i).op (u i)) =
      (X.presheaf.germ (U i ⊓ U j) x hx')
        (X.presheaf.map (homOfLE inf_le_right : U i ⊓ U j ⟶ U j).op (u j))
    rw [X.presheaf.germ_res_apply (homOfLE inf_le_left) x hx',
      X.presheaf.germ_res_apply (homOfLE inf_le_right) x hx', hu i x hx'.1, hu j x hx'.2]
  obtain ⟨v,hv,_⟩ := X.sheaf.existsUnique_gluing' U W (fun x ↦ homOfLE (hW x)) hCover u hc
  refine ⟨v, fun x h ↦ ?_⟩
  let i : W := ⟨x,h⟩
  have he := X.presheaf.germ_res_apply (homOfLE (hW i)) x (hx i) v
  have hv' : X.presheaf.map (homOfLE (hW i)).op v = u i := hv i
  rw [hv', hu i] at he
  exact he.symm

private theorem exists_section_pullback {X Y : LocallyRingedSpace.{0}} {p : X → Y} (hp : Continuous p)
    (F : ∀ x, R Y (p x) →+* R X x)
    (hr : ∀ (x : X) (s : Family Y p), RegularAt Y s x →
      RegularAt X (p := id) (fun u ↦ F u (s u)) x)
    (W : Opens Y) (s : Y.presheaf.obj (op W)) :
    ∃ v : X.presheaf.obj (op ((Opens.map (TopCat.ofHom ⟨p,hp⟩)).obj W)),
      ∀ (x : X) (hx : p x ∈ W),
        X.presheaf.germ ((Opens.map (TopCat.ofHom ⟨p,hp⟩)).obj W) x hx v =
          F x (Y.presheaf.germ W (p x) hx s) := by
  classical
  let v : Family Y p := fun x ↦ if hx : p x ∈ W then Y.presheaf.germ W _ hx s else 0
  have h (x : X) (hx : p x ∈ W) : RegularAt Y v x := by
    refine ⟨W,s,?_⟩
    filter_upwards [hp.continuousAt.eventually (W.isOpen.mem_nhds hx)] with y hy
    have hy' : p y ∈ W := hy
    exact ⟨hy',by simp only [v, hy', ↓reduceDIte]⟩
  obtain ⟨u,hu⟩ := gluing_of_regular_family X ((Opens.map (TopCat.ofHom ⟨p,hp⟩)).obj W)
    (fun x ↦ F x (v x)) (fun x hx ↦ hr x v (h x hx))
  exact ⟨u, fun x hx ↦ (hu x hx).trans (by simp [v,hx])⟩

/-- A local family of ring maps on germs that preserves local representability comes from a morphism. -/
theorem exists_lrs_map_of_stalk_family {X Y : LocallyRingedSpace.{0}} {p : X → Y} (hp : Continuous p)
    (F : ∀ x, R Y (p x) →+* R X x)
    (hLocal : ∀ x, IsLocalHom (F x))
    (hr : ∀ (x : X) (s : Family Y p), RegularAt Y s x →
      RegularAt X (p := id) (fun u ↦ F u (s u)) x) :
    ∃ f : X ⟶ Y, ∃ hb : ∀ x, f.base x = p x, ∀ x, pull f (hb x) = F x := by
  classical
  let b : X.toTopCat ⟶ Y.toTopCat := TopCat.ofHom ⟨p,hp⟩
  choose T hT using exists_section_pullback hp F hr
  have hT' (W : Opens Y) (s : Y.presheaf.obj (op W)) (x : X)
      (hx : x ∈ (Opens.map b).obj W) :
      X.sheaf.presheaf.germ ((Opens.map b).obj W) x hx (T W s) =
        F x (Y.presheaf.germ W (p x) hx s) := hT W s x hx
  let c : Y.presheaf ⟶ b _* X.presheaf := {
    app W := CommRingCat.ofHom {
      toFun := T W.unop
      map_one' := by
        apply TopCat.Presheaf.section_ext X.sheaf ((Opens.map b).obj W.unop)
        intro x hx
        rw [hT' W.unop 1 x hx, map_one, map_one, map_one]
      map_zero' := by
        apply TopCat.Presheaf.section_ext X.sheaf ((Opens.map b).obj W.unop)
        intro x hx
        rw [hT' W.unop 0 x hx, map_zero, map_zero, map_zero]
      map_mul' := by
        intro s t
        apply TopCat.Presheaf.section_ext X.sheaf ((Opens.map b).obj W.unop)
        intro x hx
        rw [hT' W.unop (s*t) x hx, map_mul, map_mul, map_mul, ← hT' W.unop s x hx, ← hT' W.unop t x hx]
      map_add' := by
        intro s t
        apply TopCat.Presheaf.section_ext X.sheaf ((Opens.map b).obj W.unop)
        intro x hx
        rw [hT' W.unop (s+t) x hx, map_add, map_add, map_add, ← hT' W.unop s x hx, ← hT' W.unop t x hx] }
    naturality W V j := by
      apply CommRingCat.hom_ext
      ext s
      apply TopCat.Presheaf.section_ext X.sheaf ((Opens.map b).obj V.unop)
      intro x hx
      let i := (Opens.map b).map j.unop
      change X.presheaf.germ _ x hx (T V.unop (Y.presheaf.map j s)) =
        X.presheaf.germ _ x hx (X.presheaf.map i.op (T W.unop s))
      rw [hT V.unop _ x hx, X.presheaf.germ_res_apply i x hx,
        hT W.unop _ x ((leOfHom j.unop) hx)]
      exact congrArg (F x) (Y.presheaf.germ_res_apply j.unop (p x) hx s) }
  let f₀ : X.toPresheafedSpace ⟶ Y.toPresheafedSpace := ⟨b,c⟩
  have hStalk (x : X) : (f₀.stalkMap x).hom = F x := by
    ext z
    obtain ⟨U,hx,s,hs⟩ := Y.presheaf.exists_germ_eq z
    rw [← hs, PresheafedSpace.stalkMap_germ_apply f₀ U x hx s]
    exact hT U s x hx
  let f : X ⟶ Y := ⟨f₀, fun x ↦ hStalk x ▸ hLocal x⟩
  exact ⟨f, fun _ ↦ rfl, hStalk⟩

/-- Realize a continuous base map and regular local stalk maps as a complex analytic map. -/
theorem exists_analytic_map_of_stalk_family {U V : Space} {p : U.obj.left → V.obj.left} (hp : Continuous p)
    (F : ∀ x, R V.obj.left (p x) →+* R U.obj.left x)
    (hLocal : ∀ x, IsLocalHom (F x))
    (hConst : ∀ x c, F x (constAt V (p x) c) = constAt U x c)
    (hr : ∀ (x : U.obj.left) (s : Family V.obj.left p), RegularAt V.obj.left s x →
      RegularAt U.obj.left (p := id) (fun u ↦ F u (s u)) x) :
    ∃ f : U ⟶ V, ∃ hb : ∀ x, f.hom.left.base x = p x, ∀ x, pull f.hom.left (hb x) = F x := by
  obtain ⟨f,hb,hpull⟩ := exists_lrs_map_of_stalk_family hp F hLocal hr
  have hex (x : U.obj.left) {y : V.obj.left} (h : f.base x = y) (c : ℂ) :
      pull f (x := x) rfl (constAt V _ c) = pull f h (constAt V y c) := by
    subst y
    rfl
  have hOver : f ≫ V.obj.hom = U.obj.hom := over_of_const f (fun x c ↦ by
    rw [hex x (hb x), hpull x, hConst])
  exact ⟨ObjectProperty.homMk (Over.homMk f hOver),hb,hpull⟩

end FormalNeighborhoods.CylinderCover
