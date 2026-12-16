module

public import FormalNeighborhoods.Cylinder.Realize
public import FormalNeighborhoods.Quotient.Boundary
import Mathlib.CategoryTheory.Endomorphism

/-! # Descent along the two generators of the universal deck action -/
@[expose] public section
noncomputable section

namespace FormalNeighborhoods.CylinderCover

open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry TauCeti
open LocallyRingedSpace
open scoped Manifold ContDiff

/-- Automorphisms of the full formal-plane tower. -/
abbrev DeckAut := CategoryTheory.Aut formalPlane

private theorem commutative_deck {a b : formalPlane ≅ formalPlane}
    (h : a.hom ≫ b.hom = b.hom ≫ a.hom) : Commute (Aut.of a) (Aut.of b) := by
  apply Aut.isoEquiv.injective
  apply Iso.ext
  exact h.symm

private theorem inverse_invariant {D : Diagram} (a : formalPlane ≅ formalPlane)
    (f : formalPlane ⟶ D) (hf : a.hom ≫ f = f) : a.inv ≫ f = f := by
  rw [← hf]
  rw [Iso.inv_hom_id_assoc, hf]

private theorem powers_invariant {D : Diagram} (a : DeckAut)
    (f : formalPlane ⟶ D) (hf : a.asIso.hom ≫ f = f) (n : ℤ) :
    (a^n).asIso.hom ≫ f = f := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one]
    change (a.asIso.hom ≫ (a ^ (n : ℤ)).asIso.hom) ≫ f = f
    rw [Category.assoc, ih, hf]
  | pred n ih =>
    rw [zpow_sub, zpow_one]
    change (a.asIso.inv ≫ (a ^ (-(n : ℤ))).asIso.hom) ≫ f = f
    rw [Category.assoc, ih, inverse_invariant a.asIso f hf]

private theorem inverse_axis (a : DeckAut) (t : ℂ)
    (ha : ∀ m x, Quotient.axis m ((component a.asIso.hom m).base x) = Quotient.axis m x + t)
    (m : ℕ) (x : stage formalPlane m) :
    Quotient.axis m ((component a.asIso.inv m).base x) = Quotient.axis m x - t := by
  have he := ha m ((component a.asIso.inv m).base x)
  have hc : (component a.asIso.hom m).base ((component a.asIso.inv m).base x) = x :=
    congrArg (fun u ↦ (component u m).base x) a.asIso.inv_hom_id
  rw [hc] at he
  linear_combination -he

private theorem powers_axis (a : DeckAut) (t : ℂ)
    (ha : ∀ m x, Quotient.axis m ((component a.asIso.hom m).base x) = Quotient.axis m x + t)
    (n : ℤ) (m : ℕ) (x : stage formalPlane m) :
    Quotient.axis m ((component ((a^n).asIso.hom) m).base x) = Quotient.axis m x + (n : ℂ)*t := by
  induction n using Int.induction_on generalizing x with
  | zero => simp; rfl
  | succ n ih =>
    rw [zpow_add, zpow_one]
    change Quotient.axis m (((component ((a ^ (n : ℤ)).asIso.hom) m).base)
      ((component a.asIso.hom m).base x)) = _
    rw [ih, ha]
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub, zpow_one]
    change Quotient.axis m (((component ((a ^ (-(n : ℤ))).asIso.hom) m).base)
      ((component a.asIso.inv m).base x)) = _
    rw [ih, inverse_axis a t ha]
    push_cast
    ring

private def deckOf (a b : DeckAut) (l : Quotient.Lattice) : formalPlane ⟶ formalPlane :=
  (a^l.1).asIso.hom ≫ (b^l.2).asIso.hom

private theorem deckOf_zero (a b : DeckAut) : deckOf a b 0 = 𝟙 formalPlane := by
  simp [deckOf]

private theorem deckOf_add (a b : DeckAut) (hc : Commute a b) (l k : Quotient.Lattice) :
    deckOf a b (l+k) = deckOf a b l ≫ deckOf a b k := by
  have hm : (a ^ k.1).asIso.hom ≫ (b ^ l.2).asIso.hom =
      (b ^ l.2).asIso.hom ≫ (a ^ k.1).asIso.hom := by
    exact congrArg (fun x : DeckAut ↦ x.asIso.hom) ((hc.zpow_zpow k.1 l.2).eq.symm)
  unfold deckOf
  rw [Prod.fst_add, Prod.snd_add, zpow_add, zpow_add]
  change ((a ^ k.1).asIso.hom ≫ (a ^ l.1).asIso.hom) ≫
      ((b ^ k.2).asIso.hom ≫ (b ^ l.2).asIso.hom) = _
  have hA : (a^k.1).asIso.hom ≫ (a^l.1).asIso.hom = (a^l.1).asIso.hom ≫ (a^k.1).asIso.hom :=
    congrArg (fun x : DeckAut ↦ x.asIso.hom) (((Commute.refl a).zpow_zpow l.1 k.1).eq)
  have hB : (b^k.2).asIso.hom ≫ (b^l.2).asIso.hom = (b^l.2).asIso.hom ≫ (b^k.2).asIso.hom :=
    congrArg (fun x : DeckAut ↦ x.asIso.hom) (((Commute.refl b).zpow_zpow l.2 k.2).eq)
  rw [hA, hB]
  simp only [Category.assoc]
  rw [← Category.assoc (a ^ k.1).asIso.hom, hm, Category.assoc]

private theorem deckOf_invariant {D : Diagram} (a b : DeckAut) (f : formalPlane ⟶ D)
    (ha : a.asIso.hom ≫ f = f) (hb : b.asIso.hom ≫ f = f) (l : Quotient.Lattice) :
    deckOf a b l ≫ f = f := by
  rw [deckOf, Category.assoc, powers_invariant b f hb, powers_invariant a f ha]

private theorem deckOf_axis {d : Data} (a b : DeckAut)
    (ha : ∀ m x, Quotient.axis m ((component a.asIso.hom m).base x) = Quotient.axis m x + 1)
    (hb : ∀ m x, Quotient.axis m ((component b.asIso.hom m).base x) = Quotient.axis m x + d.τ)
    (l : Quotient.Lattice) (m : ℕ) (x : stage formalPlane m) :
    Quotient.axis m ((component (deckOf a b l) m).base x) = d.shift l (Quotient.axis m x) := by
  change Quotient.axis m ((component (b^l.2).asIso.hom m).base
    ((component (a^l.1).asIso.hom m).base x)) = _
  rw [powers_axis b d.τ hb, powers_axis a 1 ha]
  simp [Data.shift]


theorem projection_base_from_zero {d : Data} {D : Diagram}
    (e : Quotient.elliptic d ≅ D.obj 0) (p : formalPlane ⟶ D)
    (h0 : ∀ x, (component p 0).base x =
      e.hom.hom.left.base (ULift.up (d.proj (Quotient.axis 0 x))))
    (m : ℕ) (x : stage formalPlane m) :
    (component p m).base x = point D (e.hom.hom.left.base (ULift.up (d.proj (Quotient.axis m x)))) m := by
  let y := (Quotient.axis 0).symm (Quotient.axis m x)
  have he : point formalPlane y m = x :=
    (Quotient.axis m).injective ((Quotient.axis_natural (homOfLE (Nat.zero_le m)) y).trans
      ((Quotient.axis 0).apply_symm_apply _))
  calc
    _ = (component p m).base (point formalPlane y m) := congrArg (component p m).base he.symm
    _ = point D ((component p 0).base y) m := point_natural p y m
    _ = _ := by rw [h0, show Quotient.axis 0 y = Quotient.axis m x from (Quotient.axis 0).apply_symm_apply _]

private theorem projection_onto {d : Data} {D : Diagram} (hD : IsSmoothFormalSurface D)
    (e : Quotient.elliptic d ≅ D.obj 0) (p : formalPlane ⟶ D)
    (h0 : ∀ x, (component p 0).base x =
      e.hom.hom.left.base (ULift.up (d.proj (Quotient.axis 0 x))))
    (m : ℕ) : Function.Surjective (component p m).base := by
  intro x
  obtain ⟨y,hy⟩ := (hD.1 m).surjective x
  obtain ⟨z,hz⟩ := _root_.Quotient.exists_rep (e.inv.hom.left.base y).down
  have he : e.hom.hom.left.base (ULift.up (d.proj z)) = y := by
    have hUp : (ULift.up (d.proj z) : (Quotient.elliptic d).obj.left) = e.inv.hom.left.base y := ULift.ext hz
    exact (congrArg e.hom.hom.left.base hUp).trans (congrArg (fun f ↦ f.hom.left.base y) e.inv_hom_id)
  exact ⟨(Quotient.axis m).symm z, by
    rw [projection_base_from_zero e p h0, Homeomorph.apply_symm_apply, he]
    exact hy⟩

private theorem eq_proj_of_projection_eq {d : Data} {D : Diagram} (hD : IsSmoothFormalSurface D)
    (e : Quotient.elliptic d ≅ D.obj 0) (p : formalPlane ⟶ D)
    (h0 : ∀ x, (component p 0).base x =
      e.hom.hom.left.base (ULift.up (d.proj (Quotient.axis 0 x))))
    (m : ℕ) {x y : stage formalPlane m} (hh : (component p m).base x = (component p m).base y) :
    d.proj (Quotient.axis m x) = d.proj (Quotient.axis m y) := by
  rw [projection_base_from_zero e p h0, projection_base_from_zero e p h0] at hh
  have h := (hD.1 m).injective hh
  have eq (z : (Quotient.elliptic d).obj.left) :
      e.inv.hom.left.base (e.hom.hom.left.base z) = z :=
    congrArg (fun f ↦ f.hom.left.base z) e.hom_inv_id
  have he := congrArg e.inv.hom.left.base h
  have hUp : (ULift.up (d.proj (Quotient.axis m x)) : (Quotient.elliptic d).obj.left) =
      ULift.up (d.proj (Quotient.axis m y)) := (eq _).symm.trans (he.trans (eq _))
  exact congrArg ULift.down hUp

private def deckPresentation {d : Data} {D : Diagram} (hD : IsSmoothFormalSurface D)
    (e : Quotient.elliptic d ≅ D.obj 0) (p : formalPlane ⟶ D) (a b : DeckAut)
    (ha : ∀ m x, Quotient.axis m ((component a.asIso.hom m).base x) = Quotient.axis m x + 1)
    (hb : ∀ m x, Quotient.axis m ((component b.asIso.hom m).base x) = Quotient.axis m x + d.τ)
    (hc : Commute a b)
    (h0 : ∀ x, (component p 0).base x =
      e.hom.hom.left.base (ULift.up (d.proj (Quotient.axis 0 x))))
    (hl : ∀ m, IsLocalHomeomorph (component p m).base)
    (hi : a.asIso.hom ≫ p = p ∧ b.asIso.hom ≫ p = p) (m : ℕ) :
    Quotient.Action (formalPlane.obj m) (stage D m).toTopCat where
  q := (component p m).base
  act l := component (deckOf a b l) m
  zero := by rw [deckOf_zero]; rfl
  add l k := by rw [deckOf_add a b hc]; rfl
  localHomeo := hl m
  onto := projection_onto hD e p h0 m
  invariant l x := congrArg (fun f ↦ (component f m).base x) (deckOf_invariant a b p hi.1 hi.2 l)
  transitive x y he := by
    obtain ⟨l,hl⟩ := Quotient.exists_shift d (eq_proj_of_projection_eq hD e p h0 m he)
    exact ⟨l,(Quotient.axis m).injective ((deckOf_axis a b ha hb l m x).trans hl)⟩
  free l k x he := by
    apply Quotient.shift_injective d (Quotient.axis m x)
    exact (deckOf_axis a b ha hb l m x).symm.trans
      ((congrArg (Quotient.axis m) he).trans (deckOf_axis a b ha hb k m x))
  over l := Over.w ((deckOf a b l).app m).hom

private theorem quotient_map_iso {X Y : Space} (A : Quotient.Action X Y.obj.left.toTopCat)
    (p : X ⟶ Y) (hp : A.q = p.hom.left.base)
    (hInv : ∀ l, A.act l ≫ p.hom.left = p.hom.left)
    (hs : ∀ x, IsIso (p.hom.left.stalkMap x)) : IsIso (A.desc p hInv) := by
  let f := (A.desc p hInv).hom.left
  have hBase (x : Y.obj.left) : f.base x = x := by
    obtain ⟨y,rfl⟩ := A.onto x
    have he := congrArg (fun g ↦ g.hom.left.base y) (A.map_desc p hInv)
    change f.base (A.q y) = p.hom.left.base y at he
    exact he.trans (congrArg (fun g : X.obj.left.toTopCat ⟶ Y.obj.left.toTopCat ↦ g y) hp.symm)
  have hf : IsHomeomorph f.base := by
    change IsHomeomorph (show Y.obj.left → Y.obj.left from f.base)
    rw [show (show Y.obj.left → Y.obj.left from f.base) = _root_.id from funext hBase]
    exact (Homeomorph.refl _).isHomeomorph
  have hS (x : A.obj.obj.left) : IsIso (f.stalkMap x) := by
    obtain ⟨y, rfl⟩ := A.onto x
    let g := A.map.hom.left
    have h₁ : IsIso (g.stalkMap y) := A.toPresentation.π_stalk y
    have he : g ≫ f = p.hom.left := congrArg (fun g ↦ g.hom.left) (A.map_desc p hInv)
    have h₂ : IsIso (f.stalkMap (g.base y) ≫ g.stalkMap y) := by
      have h : IsIso ((g ≫ f).stalkMap y) := by rw [he]; exact hs y
      rw [stalkMap_comp] at h
      exact h
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h₁ h₂
  have hi := IsOpenImmersion.of_stalk_iso f hf.isOpenEmbedding (stalk_iso := hS)
  have he : Epi f.base := (TopCat.epi_iff_surjective _).mpr hf.surjective
  have hh : IsIso ((Over.forget _).map (A.desc p hInv).hom) := IsOpenImmersion.to_iso f
  have hb : IsIso (A.desc p hInv).hom := isIso_of_reflects_iso _ (Over.forget _)
  exact (ObjectProperty.isIso_hom_iff _).mp hb

/-- Two commuting deck generators give descent through every smooth formal tower covered by the plane. -/
theorem deck_descent {d : Data} {D : Diagram} (hD : IsSmoothFormalSurface D)
    (e : Quotient.elliptic d ≅ D.obj 0) (p : formalPlane ⟶ D)
    (a b : formalPlane ≅ formalPlane)
    (ha : ∀ m x, Quotient.axis m ((component a.hom m).base x) = Quotient.axis m x + 1)
    (hb : ∀ m x, Quotient.axis m ((component b.hom m).base x) = Quotient.axis m x + d.τ)
    (hc : a.hom ≫ b.hom = b.hom ≫ a.hom)
    (h0 : ∀ x, (component p 0).base x =
      e.hom.hom.left.base (ULift.up (d.proj (Quotient.axis 0 x))))
    (hl : ∀ m, IsLocalHomeomorph (component p m).base ∧ ∀ x, IsIso ((component p m).stalkMap x))
    (hi : a.hom ≫ p = p ∧ b.hom ≫ p = p) :
    ∀ (T : Diagram) (f : formalPlane ⟶ T), a.hom ≫ f = f → b.hom ≫ f = f → ∃! g : D ⟶ T, p ≫ g = f := by
  intro T f hf₁ hf₂
  let A := deckPresentation hD e p (Aut.of a) (Aut.of b) ha hb (commutative_deck hc) h0 (fun m ↦ (hl m).1) hi
  have hp (m : ℕ) (l : Quotient.Lattice) : (A m).act l ≫ (p.app m).hom.left = (p.app m).hom.left :=
    congrArg (fun g ↦ (g.app m).hom.left) (deckOf_invariant (Aut.of a) (Aut.of b) p hi.1 hi.2 l)
  have hf (m : ℕ) (l : Quotient.Lattice) : (A m).act l ≫ (f.app m).hom.left = (f.app m).hom.left :=
    congrArg (fun g ↦ (g.app m).hom.left) (deckOf_invariant (Aut.of a) (Aut.of b) f hf₁ hf₂ l)
  let χ (m : ℕ) := (A m).desc (p.app m) (hp m)
  have hχ (m : ℕ) : (A m).map ≫ χ m = p.app m := (A m).map_desc _ _
  have hiχ (m : ℕ) : IsIso (χ m) :=
    quotient_map_iso (A m) (p.app m) rfl (hp m) (hl m).2
  have hEpi (m : ℕ) : Epi (p.app m) := by
    rw [← hχ]
    infer_instance
  let g (m : ℕ) := inv (χ m) ≫ (A m).desc (f.app m) (hf m)
  have hg (m : ℕ) : p.app m ≫ g m = f.app m := by
    change p.app m ≫ inv (χ m) ≫ (A m).desc (f.app m) (hf m) = _
    rw [← hχ, Category.assoc, IsIso.hom_inv_id_assoc, (A m).map_desc]
  have hn {i j : ℕ} (u : i ⟶ j) : D.map u ≫ g j = g i ≫ T.map u := by
    apply (cancel_epi (p.app i)).mp
    rw [← Category.assoc, ← p.naturality, Category.assoc, hg, ← Category.assoc, hg, f.naturality]
  refine ⟨⟨g,fun _ _ u ↦ hn u⟩, NatTrans.ext (funext hg),fun k he ↦ ?_⟩
  apply NatTrans.ext
  funext m
  exact (cancel_epi (p.app m)).mp ((NatTrans.congr_app he m).trans (hg m).symm)

end FormalNeighborhoods.CylinderCover
