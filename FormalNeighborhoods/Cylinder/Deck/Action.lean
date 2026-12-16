module

public import FormalNeighborhoods.Cylinder.Deck.Descent

/-! # Deck transformations of a stalkwise isomorphic universal cylinder -/
@[expose] public section
noncomputable section

namespace FormalNeighborhoods.CylinderCover

open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry TauCeti
open LocallyRingedSpace

private theorem analytic_hom_ext_of_pull {X Y : Space} {f g : X ⟶ Y}
    (h : ∀ x, f.hom.left.base x = g.hom.left.base x)
    (hs : ∀ x, pull f.hom.left (h x) = pull g.hom.left (x := x) rfl) : f = g :=
  Quotient.cas_ext (LocallyRingedSpace.Hom.ext_of_base_pull h hs)

/-- For fixed base map, two lifts through a locally stalk-isomorphic projection agree. -/
theorem analytic_lift_unique {X Y Z : Space} {f g : X ⟶ Y} {p : Y ⟶ Z}
    (hp : ∀ y, IsIso (p.hom.left.stalkMap y)) (he : f ≫ p = g ≫ p)
    (hb : ∀ x, f.hom.left.base x = g.hom.left.base x) : f = g := by
  apply analytic_hom_ext_of_pull hb
  intro x
  have hh : (pull f.hom.left (hb x)).comp (pull p.hom.left (x := g.hom.left.base x) rfl) =
      (pull g.hom.left (x := x) rfl).comp (pull p.hom.left (x := g.hom.left.base x) rfl) := by
    exact pull_square _ _ _ _ (congrArg (fun v ↦ v.hom.left) he) (hb x) rfl rfl rfl
  ext u
  have := hp (g.hom.left.base x)
  obtain ⟨v,rfl⟩ := (pull_bijective p.hom.left (x := g.hom.left.base x) rfl).surjective u
  exact DFunLike.congr_fun hh v

/-- Lift an automorphism of the base of a locally stalk-isomorphic projection. -/
private theorem exists_deck_stage {X Y : Space} (p : X ⟶ Y)
    (hp : ∀ x, IsIso (p.hom.left.stalkMap x))
    (γ : X.obj.left → X.obj.left) (hγ : Continuous γ)
    (hInv : ∀ x, p.hom.left.base (γ x) = p.hom.left.base x) :
    ∃ b : X ⟶ X, (∀ x, b.hom.left.base x = γ x) ∧ b ≫ p = p := by
  let L (x : X.obj.left) : R Y.obj.left (p.hom.left.base x) ≃+* R X.obj.left x :=
    (asIso (p.hom.left.stalkMap x)).commRingCatIsoToRingEquiv
  let M (x : X.obj.left) : R Y.obj.left (p.hom.left.base x) ≃+* R X.obj.left (γ x) :=
    RingEquiv.ofBijective (pull p.hom.left (hInv x)) (pull_bijective p.hom.left (hInv x))
  let F (x : X.obj.left) : R X.obj.left (γ x) →+* R X.obj.left x :=
    ((M x).symm.trans (L x)).toRingHom
  have he (x : X.obj.left) (v : R Y.obj.left (p.hom.left.base x)) :
      F x (pull p.hom.left (hInv x) v) = pull p.hom.left (x := x) rfl v := by
    change L x ((M x).symm (M x v)) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  have hLocal (x : X.obj.left) : IsLocalHom (F x) :=
    IsLocalHom.of_surjective _ ((M x).symm.trans (L x)).surjective
  have hConst (x : X.obj.left) (c : ℂ) : F x (constAt X (γ x) c) = constAt X x c := by
    rw [← pull_const p (hInv x) c, he, pull_const p rfl]
  have hr (x : X.obj.left) (s : Family X.obj.left γ) (hs : RegularAt X.obj.left s x) :
      RegularAt X.obj.left (p := id) (fun u ↦ F u (s u)) x := by
    have hu := regular_lift hs hγ.continuousAt p.hom.left.base.hom.continuous.continuousAt
      (fun t ↦ pull p.hom.left (hInv t))
      (fun _ h ↦ h.pullback p.hom.left hInv) ⟨(M x).symm (s x), (M x).apply_symm_apply _⟩
    obtain ⟨v,hv,heq⟩ := hu
    apply (hv.pullback p.hom.left (p := id) (fun _ ↦ rfl)).congr
    filter_upwards [heq] with t ht
    rw [← ht, he]
  obtain ⟨b,hb,hbF⟩ := exists_analytic_map_of_stalk_family hγ F hLocal hConst hr
  refine ⟨b,hb,?_⟩
  have hbase (x : X.obj.left) : (b ≫ p).hom.left.base x = p.hom.left.base x :=
    (congrArg p.hom.left.base (hb x)).trans (hInv x)
  apply analytic_hom_ext_of_pull hbase
  intro x
  change pull (b.hom.left ≫ p.hom.left) (hbase x) = _
  rw [← pull_comp _ _ (hb x) (hInv x), hbF x]
  ext v
  exact he x v


private def shiftBase (d : Data) (l : Quotient.Lattice) (m : ℕ) :
    stage formalPlane m → stage formalPlane m :=
  fun x ↦ (Quotient.axis m).symm (d.shift l (Quotient.axis m x))

private theorem shiftBase_axis (d : Data) (l : Quotient.Lattice) (m : ℕ) (x : stage formalPlane m) :
    Quotient.axis m (shiftBase d l m x) = d.shift l (Quotient.axis m x) :=
  (Quotient.axis m).apply_symm_apply _

private theorem shiftBase_continuous (d : Data) (l : Quotient.Lattice) (m : ℕ) :
    Continuous (shiftBase d l m) :=
  (Quotient.axis m).symm.continuous.comp (((Quotient.axis m).continuous.add_const _).add_const _)

private theorem exists_deck_natTrans {d : Data} {D : Diagram}
    (e : Quotient.elliptic d ≅ D.obj 0) (p : formalPlane ⟶ D)
    (h0 : ∀ x, (component p 0).base x =
      e.hom.hom.left.base (ULift.up (d.proj (Quotient.axis 0 x))))
    (hl : ∀ m x, IsIso ((component p m).stalkMap x)) (l : Quotient.Lattice) :
    ∃ b : formalPlane ⟶ formalPlane, (∀ m x, (component b m).base x = shiftBase d l m x) ∧ b ≫ p = p := by
  have hb (m : ℕ) (x : stage formalPlane m) : (component p m).base (shiftBase d l m x) =
      (component p m).base x := by
    simp only [projection_base_from_zero e p h0, shiftBase_axis, Quotient.proj_shift]
  choose b hBase hOver using fun m ↦ exists_deck_stage (p.app m) (hl m)
    (shiftBase d l m) (shiftBase_continuous d l m) (hb m)
  have hn {i j : ℕ} (u : i ⟶ j) : formalPlane.map u ≫ b j = b i ≫ formalPlane.map u := by
    apply analytic_lift_unique (p := p.app j) (hl j)
    · rw [Category.assoc (formalPlane.map u), hOver j, Category.assoc (b i),
        p.naturality, ← Category.assoc (b i), hOver i]
    · intro x
      apply (Quotient.axis j).injective
      change Quotient.axis j ((b j).hom.left.base ((formalPlane.map u).hom.left.base x)) =
        Quotient.axis j ((formalPlane.map u).hom.left.base ((b i).hom.left.base x))
      rw [hBase, shiftBase_axis, Quotient.axis_natural, Quotient.axis_natural, hBase, shiftBase_axis]
  exact ⟨⟨b,fun _ _ u ↦ hn u⟩, hBase, NatTrans.ext (funext hOver)⟩

private theorem deck_natTrans_unique {D : Diagram} (p : formalPlane ⟶ D)
    (hl : ∀ m x, IsIso ((component p m).stalkMap x)) {b c : formalPlane ⟶ formalPlane}
    (hb : b ≫ p = p) (hc : c ≫ p = p)
    (he : ∀ m x, Quotient.axis m ((component b m).base x) = Quotient.axis m ((component c m).base x)) :
    b = c := by
  apply NatTrans.ext
  funext m
  exact analytic_lift_unique (hl m) (NatTrans.congr_app (hb.trans hc.symm) m)
    (fun x ↦ (Quotient.axis m).injective (he m x))

/-- Each lattice translation lifts to an automorphism of the formal plane over the given projection. -/
theorem exists_deck_lattice {d : Data} {D : Diagram} (e : Quotient.elliptic d ≅ D.obj 0)
    (p : formalPlane ⟶ D) (h0 : ∀ x, (component p 0).base x =
      e.hom.hom.left.base (ULift.up (d.proj (Quotient.axis 0 x))))
    (hl : ∀ m x, IsIso ((component p m).stalkMap x)) (l : Quotient.Lattice) :
    ∃ b : formalPlane ≅ formalPlane,
      (∀ m x, Quotient.axis m ((component b.hom m).base x) = d.shift l (Quotient.axis m x)) ∧ b.hom ≫ p = p := by
  obtain ⟨b,hb,hb'⟩ := exists_deck_natTrans e p h0 hl l
  obtain ⟨c,hc,hc'⟩ := exists_deck_natTrans e p h0 hl (-l)
  have hbc : (b ≫ c) ≫ p = p := by rw [Category.assoc, hc', hb']
  have hcb : (c ≫ b) ≫ p = p := by rw [Category.assoc, hb', hc']
  have hbI : b ≫ c = 𝟙 formalPlane := by
    apply deck_natTrans_unique p hl hbc (Category.id_comp p)
    intro m x
    change Quotient.axis m ((component c m).base ((component b m).base x)) = Quotient.axis m x
    rw [hc, shiftBase_axis, hb, shiftBase_axis]
    simp [Data.shift]
    ring
  have hcI : c ≫ b = 𝟙 formalPlane := by
    apply deck_natTrans_unique p hl hcb (Category.id_comp p)
    intro m x
    change Quotient.axis m ((component b m).base ((component c m).base x)) = Quotient.axis m x
    rw [hb, shiftBase_axis, hc, shiftBase_axis]
    simp [Data.shift]
    ring
  exact ⟨⟨b,c,hbI,hcI⟩, fun m x ↦ (congrArg (Quotient.axis m) (hb m x)).trans (shiftBase_axis d l m x), hb'⟩

/-- Two deck lifts of lattice translations commute. -/
theorem deck_lattice_commute {d : Data} {D : Diagram} (p : formalPlane ⟶ D)
    (hl : ∀ m x, IsIso ((component p m).stalkMap x)) {a b : formalPlane ≅ formalPlane}
    (ha : a.hom ≫ p = p) (hb : b.hom ≫ p = p) (l k : Quotient.Lattice)
    (haBase : ∀ m x, Quotient.axis m ((component a.hom m).base x) = d.shift l (Quotient.axis m x))
    (hbBase : ∀ m x, Quotient.axis m ((component b.hom m).base x) = d.shift k (Quotient.axis m x)) :
    a.hom ≫ b.hom = b.hom ≫ a.hom := by
  apply deck_natTrans_unique p hl (by rw [Category.assoc,hb,ha]) (by rw [Category.assoc,ha,hb])
  intro m x
  change Quotient.axis m ((component b.hom m).base ((component a.hom m).base x)) =
    Quotient.axis m ((component a.hom m).base ((component b.hom m).base x))
  rw [haBase,hbBase,hbBase,haBase]
  unfold Data.shift
  ring

/-- The second period lifts to a deck automorphism of the formal plane. -/
theorem exists_deck {d : Data} {D : Diagram} (_hD : IsSmoothFormalSurface D)
    (e : Quotient.elliptic d ≅ D.obj 0) (p : formalPlane ⟶ D)
    (h0 : ∀ x, (component p 0).base x =
      e.hom.hom.left.base (ULift.up (d.proj (Quotient.axis 0 x))))
    (hl : ∀ m, IsLocalHomeomorph (component p m).base ∧ ∀ x, IsIso ((component p m).stalkMap x)) :
    ∃ b : formalPlane ≅ formalPlane,
      (∀ m x, Quotient.axis m ((component b.hom m).base x) = Quotient.axis m x + d.τ) ∧ b.hom ≫ p = p := by
  obtain ⟨b,hb,hb'⟩ := exists_deck_lattice e p h0 (fun m ↦ (hl m).2) (0,1)
  exact ⟨b, fun m x ↦ by simpa [Data.shift] using hb m x, hb'⟩

end FormalNeighborhoods.CylinderCover
