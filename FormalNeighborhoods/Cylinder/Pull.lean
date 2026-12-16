module

public import FormalNeighborhoods.Cylinder.Stalk

/-!
# Pullback and regularity of germ families

Stalk maps are written with explicit point identifications. The corresponding pullbacks compose,
preserve locally represented families, and can transfer regularity across stalkwise
isomorphisms.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

/-- Stalk map with specified endpoint. -/
def pull (f : X ⟶ Y) {x : X} {y : Y} (e : f.base x = y) : R Y y →+* R X x := by
  subst y
  exact (f.stalkMap x).hom

theorem pull_rfl (f : X ⟶ Y) (x : X) : pull f (x := x) rfl = (f.stalkMap x).hom := rfl

/-- A locally ringed space morphism is determined by its base map and its pullbacks on stalks. -/
theorem _root_.AlgebraicGeometry.LocallyRingedSpace.Hom.ext_of_base_pull {f g : X ⟶ Y}
    (h : ∀ x, f.base x = g.base x)
    (hs : ∀ x, pull f (h x) = pull g (x := x) rfl) : f = g := by
  apply LocallyRingedSpace.Hom.ext'
  suffices hh : g.toShHom = f.toShHom from congrArg (·.hom) hh.symm
  have hb : g.base = f.base := by
    ext x
    exact (h x).symm
  refine SheafedSpace.hom_stalk_ext _ _ hb fun x ↦ ?_
  apply CommRingCat.hom_ext
  change (g.stalkMap x).hom =
    ((Y.presheaf.stalkCongr (show Inseparable (g.base x) (f.base x) by rw [h x])).hom ≫
      f.stalkMap x).hom
  have transport (y : Y) (he : f.base x = y) :
      ((Y.presheaf.stalkCongr (show Inseparable y (f.base x) by rw [he])).hom ≫
        f.stalkMap x).hom = pull f he := by
    subst y
    simp [TopCat.Presheaf.stalkCongr, pull_rfl]
  rw [transport, ← pull_rfl]
  exact (hs x).symm

theorem pull_bijective (f : X ⟶ Y) {x : X} {y : Y} (e : f.base x = y)
    [IsIso (f.stalkMap x)] : Function.Bijective (pull f e) := by
  subst y
  exact ConcreteCategory.bijective_of_isIso _

theorem pull_local (f : X ⟶ Y) {x : X} {y : Y} (e : f.base x = y) :
    IsLocalHom (pull f e) := by
  subst y
  exact f.prop x

theorem pull_id (x : X) : pull (𝟙 X) (x := x) (y := x) rfl = RingHom.id _ := by
  erw [pull_rfl,LocallyRingedSpace.stalkMap_id]
  rfl

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) {x : X} {y : Y} {z : Z}
    (hf : f.base x = y) (hg : g.base y = z) :
    (pull f hf).comp (pull g hg) = pull (f ≫ g) ((congrArg g.base hf).trans hg) := by
  subst y z
  exact congrArg CommRingCat.Hom.hom (LocallyRingedSpace.stalkMap_comp f g x).symm

theorem pull_square {W : LocallyRingedSpace.{0}} (f : X ⟶ Y) (g : Y ⟶ W)
    (u : X ⟶ Z) (v : Z ⟶ W) (he : f ≫ g = u ≫ v) {x : X} {y : Y} {z : Z} {w : W}
    (hf : f.base x = y) (hg : g.base y = w) (hu : u.base x = z) (hv : v.base z = w) :
    (pull f hf).comp (pull g hg) = (pull u hu).comp (pull v hv) := by
  rw [pull_comp,pull_comp]
  congr 1

theorem pull_germ (f : X ⟶ Y) {x : X} {y : Y} (e : f.base x = y)
    {U : Opens Y} (hy : y ∈ U) (s : Y.presheaf.obj (op U)) :
    pull f e (Y.presheaf.germ U _ hy s) =
      X.presheaf.germ ((Opens.map f.base).obj U) x (show f.base x ∈ U from e.symm ▸ hy)
        (f.c.app (op U) s) := by
  subst y
  exact PresheafedSpace.stalkMap_germ_apply f.toHom U x hy s

variable {p : A → X} {q : A → Y} {a : A}

/-- Pullback of a locally represented family of germs is locally represented along the source map.
-/
theorem RegularAt.pullback {s : Family Y q} (hs : RegularAt Y s a)
    (f : X ⟶ Y) (hf : ∀ t, f.base (p t) = q t) :
    RegularAt X (p := p) (fun t ↦ pull f (hf t) (s t)) a := by
  obtain ⟨U,u,hu⟩ := hs
  refine ⟨(Opens.map f.base).obj U,f.c.app (op U) u,?_⟩
  filter_upwards [hu] with x hx
  obtain ⟨h,e⟩ := hx
  rw [← e,pull_germ]
  exact ⟨_,rfl⟩

theorem regular_lift {s : Family X p} (hs : RegularAt X s a)
    (hp : ContinuousAt p a) (hq : ContinuousAt q a)
    (L : ∀ t, R Y (q t) →+* R X (p t))
    (hl : ∀ v : Family Y q, RegularAt Y v a → RegularAt X (p := p) (fun t ↦ L t (v t)) a)
    (h : ∃ v, L a v = s a) :
    ∃ v : Family Y q, RegularAt Y v a ∧ ∀ᶠ t in 𝓝 a, L t (v t) = s t := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv,e⟩ := exists_reg hq u
  exact ⟨v,hv,(hl v hv).eq hs hp (by rw [e,hu])⟩

/-- Regularity can be transferred back across the locally bijective stalk maps under the stated
pullback hypotheses. -/
theorem regular_reflect {s : Family Y q} (hp : ContinuousAt p a) (hq : ContinuousAt q a)
    (L : ∀ t, R Y (q t) →+* R X (p t))
    (hl : ∀ v : Family Y q, RegularAt Y v a → RegularAt X (p := p) (fun t ↦ L t (v t)) a)
    (hi : ∀ᶠ t in 𝓝 a, Function.Injective (L t))
    (hs : RegularAt X (p := p) (fun t ↦ L t (s t)) a) : RegularAt Y s a := by
  obtain ⟨v,hv,e⟩ := regular_lift hs hp hq L hl ⟨s a,rfl⟩
  apply hv.congr
  filter_upwards [hi,e] with t ht et
  exact ht et

theorem RegularAt.isUnit {s : Family X p} (hs : RegularAt X s a) (hp : ContinuousAt p a)
    (hu : IsUnit (s a)) : ∀ᶠ t in 𝓝 a, IsUnit (s t) := by
  obtain ⟨u,he⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨v,hv,ev⟩ := exists_reg hp u
  have hh : (s*v) a = (1 : Family X p) a := by rw [Pi.mul_apply,ev,he]; rfl
  exact ((hs.mul hv).eq regular_one hp hh).mono (fun x hx ↦ isUnit_iff_exists_inv.mpr ⟨v x,hx⟩)

end FormalNeighborhoods.CylinderCover
