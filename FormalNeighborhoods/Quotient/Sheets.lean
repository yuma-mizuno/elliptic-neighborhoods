module

public import FormalNeighborhoods.Quotient.Presentation

/-!
# Sections on quotient sheets

On an open set where the quotient is injective, sections extend uniquely to invariant sections
on its full preimage. This comparison leads to the local isomorphism on the quotient stalks.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Quotient
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology
open PresheafedSpace.Hom
variable {X Y Z : LocallyRingedSpace.{0}} {B : TopCat.{0}}


namespace Presentation
variable (P : Presentation X B)

/-- The open image of an upstairs open set under the quotient map. -/
def image (W : Opens X) : Opens B :=
  ⟨P.q '' W, P.localHomeo.isOpenMap _ W.isOpen⟩

theorem image_le {W : Opens X} {U : Opens B} (h : W ≤ P.upstairs U) : P.image W ≤ U := by
  rintro _ ⟨x,hx,rfl⟩
  exact h hx

theorem le_upstairs_image (W : Opens X) : W ≤ P.upstairs (P.image W) :=
  fun x hx ↦ ⟨x,hx,rfl⟩

/-- A lattice translate of the chosen upstairs open set. -/
abbrev sheet (W : Opens X) (l : Lattice) := (Opens.map (P.act l).base).obj W

theorem sheet_le (W : Opens X) (l : Lattice) : P.sheet W l ≤ P.upstairs (P.image W) :=
  fun x hx ↦ ⟨_,hx,P.invariant l x⟩

theorem sheets_cover (W : Opens X) : P.upstairs (P.image W) ≤ iSup (P.sheet W) := by
  rintro x ⟨y,hy,hxy⟩
  obtain ⟨l,hl⟩ := P.transitive x y hxy.symm
  exact Opens.mem_iSup.mpr ⟨l,show (P.act l).base x ∈ W from hl.symm ▸ hy⟩

theorem sheets_ext (W : Opens X)
    {s t : X.presheaf.obj (op (P.upstairs (P.image W)))}
    (h : ∀ l, X.presheaf.map (homOfLE (P.sheet_le W l)).op s =
      X.presheaf.map (homOfLE (P.sheet_le W l)).op t) : s = t :=
  X.toSheafedSpace.sheaf.eq_of_locally_eq' (P.sheet W) _
    (fun l ↦ homOfLE (P.sheet_le W l)) (P.sheets_cover W) s t h

/-- Translate a section to the corresponding lattice sheet using pullback. -/
abbrev translate (W : Opens X) (s : X.presheaf.obj (op W)) (l : Lattice) :
    X.presheaf.obj (op (P.sheet W l)) := (P.act l).c.app (op W) s

theorem compatible {W : Opens X} (hw : Set.InjOn P.q W) (s : X.presheaf.obj (op W)) :
    TopCat.Presheaf.IsCompatible X.presheaf (P.sheet W) (P.translate W s) := by
  intro l k
  by_cases e : l = k
  · subst k
    rfl
  · apply X.toSheafedSpace.sheaf.eq_of_locally_eq' (fun _ : Empty ↦ ⊥) _
      (fun i ↦ i.elim) _ _ _ (fun i ↦ i.elim)
    intro x hx
    exact (e (P.free l k x (hw hx.1 hx.2 ((P.invariant l x).trans (P.invariant k x).symm)))).elim

theorem shift_le (W : Opens X) (l k : Lattice) :
    P.sheet W l ≤ (Opens.map (P.act k).base).obj (P.sheet W (l-k)) := by
  intro x hx
  change (P.act k ≫ P.act (l-k)).base x ∈ W
  rw [← P.add, add_sub_cancel]
  exact hx

theorem translate_comp (W : Opens X) (s : X.presheaf.obj (op W)) (l k : Lattice) :
    (P.act k).toHom.appLE _ _ (P.shift_le W l k) (P.translate W s (l-k)) =
      P.translate W s l := by
  have eq : ((P.act k).toHom ≫ (P.act (l-k)).toHom : X.toPresheafedSpace ⟶ X.toPresheafedSpace) = (P.act l).toHom := by
    rw [← LocallyRingedSpace.comp_toHom, ← P.add, add_sub_cancel]
  unfold translate
  change ((P.act (l-k)).toHom.c.app (op W) ≫ (P.act k).toHom.appLE _ _
    (P.shift_le W l k)) s = (P.act l).toHom.c.app (op W) s
  rw [app_eq_appLE, appLE_comp_appLE, congr_appLE eq _ le_rfl, appLE_eq_app]

theorem glue_fixed {W : Opens X} (s : X.presheaf.obj (op W))
    {t : X.presheaf.obj (op (P.upstairs (P.image W)))}
    (ht : ∀ l, X.presheaf.map (homOfLE (P.sheet_le W l)).op t = P.translate W s l) :
    t ∈ Fixed.ring P.action (op (P.image W)) := by
  intro k
  apply P.sheets_ext W
  intro l
  rw [ht l, ← P.translate_comp W s l k, ← ht (l-k)]
  change ((P.act k).toHom.appLE _ _ (P.stable (P.image W) k) ≫
    X.presheaf.map (homOfLE (P.sheet_le W l)).op) t =
    (X.presheaf.map (homOfLE (P.sheet_le W (l-k))).op ≫
    (P.act k).toHom.appLE _ _ (P.shift_le W l k)) t
  rw [appLE_map,map_appLE]

theorem glue_restrict (W : Opens X) (s : X.presheaf.obj (op W))
    {t : X.presheaf.obj (op (P.upstairs (P.image W)))}
    (ht : ∀ l, X.presheaf.map (homOfLE (P.sheet_le W l)).op t = P.translate W s l) :
    X.presheaf.map (homOfLE (P.le_upstairs_image W)).op t = s := by
  have he : W ≤ P.sheet W 0 := by unfold sheet; rw [P.zero]; exact le_rfl
  have eq := congrArg (X.presheaf.map (homOfLE he).op) (ht 0)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at eq
  refine eq.trans ?_
  have h := appLE_def (P.act 0).toHom W W he
  refine (ConcreteCategory.congr_hom h.symm s).trans ?_
  rw [congr_appLE (show (P.act 0).toHom = (𝟙 X.toPresheafedSpace) by rw [P.zero, LocallyRingedSpace.id_toHom]) he le_rfl]
  refine (ConcreteCategory.congr_hom (id_appLE X.toPresheafedSpace (U := W) (V := W) le_rfl) s).trans ?_
  exact ConcreteCategory.congr_hom (X.presheaf.map_id (op W)) s

theorem fixed_restrict (W : Opens X) (t : P.space.presheaf.obj (op (P.image W)))
    (l : Lattice) :
    X.presheaf.map (homOfLE (P.sheet_le W l)).op t.val =
    P.translate W (X.presheaf.map (homOfLE (P.le_upstairs_image W)).op t.val) l := by
  have he := congrArg (X.presheaf.map (homOfLE (P.sheet_le W l)).op) (t.property l)
  refine he.symm.trans ?_
  change ((P.act l).toHom.appLE _ _ (P.stable (P.image W) l) ≫
    X.presheaf.map (homOfLE (P.sheet_le W l)).op) t.val =
    (X.presheaf.map (homOfLE (P.le_upstairs_image W)).op ≫
    (P.act l).toHom.c.app (op W)) t.val
  rw [appLE_map,app_eq_appLE,map_appLE]

/-- On an injective quotient chart restriction gives a bijection from invariant sections to sections
on one sheet. -/
theorem bijective {W : Opens X} (hw : Set.InjOn P.q W) :
    Function.Bijective (P.proj.appLE _ _ (P.le_upstairs_image W)) := by
  rw [appLE_def P.proj _ _ (P.le_upstairs_image W)]
  constructor
  · intro s t e
    apply Subtype.ext
    apply P.sheets_ext W
    intro l
    rw [P.fixed_restrict W s, P.fixed_restrict W t]
    exact congrArg (fun u ↦ P.translate W u l) e
  · intro s
    obtain ⟨t,ht,_⟩ := X.toSheafedSpace.sheaf.existsUnique_gluing' (P.sheet W) _
      (fun l ↦ homOfLE (P.sheet_le W l)) (P.sheets_cover W) _ (P.compatible hw s)
    exact ⟨⟨t,P.glue_fixed s ht⟩,P.glue_restrict W s ht⟩

end Presentation
end FormalNeighborhoods.Quotient
