module

public import FormalNeighborhoods.Cylinder.Presentation

/-!
# Local charts for families of stalks

A formal-plane chart of the thickening tower yields stalk models along a continuous family of
boundary points. Such charts can be used to test regularity locally.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff


variable {D E F : Diagram} {i j k : ℕ}
open LocallyRingedSpace holomorphicStructureSheaf Function.Periodic
variable {d : Data}

variable {z t : ℂ} {m : ℕ} {x : stage D 0}

/-- The ambient axis point at the given parameter of a family of horizontal coordinates. -/
def axisAt (t : A → ℂ) (u : A) : ambient := (t u,(0:ℂ))

/-- Regularity of a family of ambient germ values along the axis. -/
abbrev AmbientReg (t : A → ℂ) (s : ∀ u, O (t u)) (a : A) :=
  RegularAt ambient (p := axisAt t) s a

/-- Local formal-plane charts and the compatible ambient stalk models along a family of points. -/
structure Charts (D : Diagram) (p : A → stage D 0) (a : A) where
  t : A → ℂ
  cont : ContinuousAt t a
  M : ∀ u, MarkedModel D (p u) (t u)
  reg : ∀ m (s : ∀ u, O (t u)), AmbientReg t s a →
    Reg D p m (fun u ↦ (M u).proj m (s u)) a

variable {p : A → stage D 0} {a : A}

theorem charts_of_lift {U : Diagram} (f : U ⟶ D) (g : U ⟶ formalPlane)
    (hf : ∀ m, IsOpenImmersion (component f m)) (hg : ∀ m, IsOpenImmersion (component g m))
    (r : A → stage U 0) (hr : ContinuousAt r a) (he : (component f 0).base ∘ r = p) :
    Nonempty (Charts D p a) := by
  subst p
  let t (u : A) := Quotient.axis 0 ((component g 0).base (r u))
  have ht : ContinuousAt t a := (Quotient.axis 0).continuous.continuousAt.comp
    ((component g 0).base.hom.continuous.continuousAt.comp hr)
  let N := fun u ↦ markedModel f g hf hg (r u)
  refine ⟨⟨t,ht,N,fun m s hs ↦ ?_⟩⟩
  let L := fun u ↦ localPull f (r u) m
  have hp := (component f 0).base.hom.continuous.continuousAt.comp hr
  apply regular_reflect (continuousAt_profile hr m) (continuousAt_profile hp m) L
    (fun _ hv ↦ regular_localPull f hv)
    (Eventually.of_forall fun u ↦ (localPull_bijective f (r u) m (hf m)).injective)
  let v := (component g 0).base ∘ r
  have h₁ : Reg formalPlane v m (fun u ↦ (axisModel (v u)).proj m (s u)) a :=
    hs.pullback (embed m) (fun u ↦ (embed_base m _).trans
      (congrArg (fun w : ℂ ↦ (w,(0:ℂ))) (Quotient.axis_natural _ (v u))))
  apply (regular_localPull (p := r) g h₁).congr
  exact Eventually.of_forall fun u ↦
    ((RingEquiv.ofBijective (L u) (localPull_bijective f (r u) m (hf m))).apply_symm_apply _).symm

/-- Regularity tested in local formal-plane charts implies regularity in the original family of
stalks. -/
theorem regular_local_charts (hD : IsSmoothFormalSurface D) (hp : ContinuousAt p a)
    {s : Sections D p m}
    (h : ∀ {V : Set A} (ha : a ∈ V), Charts D (p ∘ (Subtype.val : V → A)) ⟨a,ha⟩ →
      Reg D (p ∘ (Subtype.val : V → A)) m (fun u ↦ s u.val) ⟨a,ha⟩) :
    Reg D p m s a := by
  obtain ⟨U,f,g,hy,hu⟩ := hD.2 (p a)
  have hf i : IsOpenImmersion (component f i) := (hu i).2.1
  let b := (component f 0).base
  let V := p ⁻¹' range b
  have ha : a ∈ V := hy
  have hn : V ∈ 𝓝 a := hp ((hf 0).base_open.isOpen_range.mem_nhds hy)
  have hc : ∀ u : V, ∃ y, b y = p u.val := fun u ↦ u.property
  choose r er using hc
  have hr : ContinuousAt r (⟨a,ha⟩ : V) := by
    apply (hf 0).base_open.isInducing.continuousAt_iff.mpr
    erw [show (component f 0).base ∘ r = p ∘ Subtype.val from funext er]
    exact hp.comp continuous_subtypeVal.continuousAt
  obtain ⟨M⟩ := charts_of_lift f g hf (fun i ↦ (hu i).2.2) r hr
    (show (component f 0).base ∘ r = p ∘ Subtype.val from funext er)
  obtain ⟨W,w,hw⟩ := h ha M
  refine ⟨W,w,?_⟩
  rw [← nhdsWithin_eq_nhds.mpr hn,← map_nhds_subtypeVal (⟨a,ha⟩ : V)]
  exact Filter.eventually_map.mpr hw

end FormalNeighborhoods.CylinderCover
