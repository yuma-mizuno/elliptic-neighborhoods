module

public import FormalNeighborhoods.Cylinder.Layer

/-!
# Local transverse parameters in regular families

The standard normal coordinate gives a regular parameter in local formal-plane charts. It
transfers to smooth formal surfaces and is a parameter on a neighborhood of the selected
boundary point.
-/

public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff


variable {D E F : Diagram} {i j k : ℕ}

open LocallyRingedSpace closedAnalyticSubspace holomorphicStructureSheaf

theorem regular_model (p : A → stage formalPlane 0) (m : ℕ) (t : A) :
    Reg formalPlane p m (fun u ↦ (axisModel (p u)).v m) t := by
  let v := ofAnalyticOnNhd (U := ⊤) (Prod.snd : Plane → ℂ) (fun _ _ ↦ analyticAt_snd)
  refine ⟨_,(embed m).c.app (op ⊤) v,Eventually.of_forall fun u ↦ ⟨trivial,?_⟩⟩
  exact (pull_germ (embed m) (x := point formalPlane (p u) m)
    ((embed_base m _).trans (congrArg (fun w : ℂ ↦ (w,(0:ℂ))) (Quotient.axis_natural _ (p u))))
    (U := ⊤) trivial v).symm

theorem regular_localPull (f : D ⟶ E) {m : ℕ} {p : A → stage D 0}
    {s : Sections E ((component f 0).base ∘ p) m} {t : A}
    (hs : Reg E ((component f 0).base ∘ p) m s t) :
    Reg D p m (fun u ↦ localPull f (p u) m (s u)) t :=
  hs.pullback (component f m) (fun u ↦ point_natural f (p u) m)

/-- Near each boundary point a regular family can be chosen whose values are transverse parameters.
-/
theorem local_parameter (hD : IsSmoothFormalSurface D) (x : stage D 0) (m : ℕ) :
    ∃ b : Sections D id m, Reg D id m b x ∧ ∀ᶠ u in 𝓝 x, Parameter D u (b u) := by
  obtain ⟨U,f,g,⟨y,rfl⟩,h⟩ := hD.2 x
  have hf i : IsOpenImmersion (component f i) := (h i).2.1
  have hg i : IsOpenImmersion (component g i) := (h i).2.2
  let M (t : stage U 0) := Model.along (x := t) g hg (axisModel ((component g 0).base t))
  let N (t : stage U 0) := Model.back f hf (M t)
  let a := (component f 0).base
  obtain ⟨b,hb,eb⟩ := exists_reg (continuousAt_profile (D := D) (z := a y)
    (p := id) continuousAt_id m) ((N y).v m)
  refine ⟨b,hb,?_⟩
  have ha : ContinuousAt a y := a.hom.continuous.continuousAt
  have hs : Reg U id m (fun u ↦ localPull f u m (b (a u))) y :=
    regular_localPull (p := id) f (s := fun u ↦ b (a u)) (hb.comp ha)
  have ht : Reg U id m (fun u ↦ (M u).v m) y :=
    regular_localPull (p := id) g (regular_model ((component g 0).base ∘ id) m y)
  have eq t : localPull f t m ((N t).v m) = (M t).v m :=
    (RingEquiv.ofBijective (localPull f t m) (localPull_bijective _ _ _ (hf m))).apply_symm_apply _
  have he := hs.eq ht (continuousAt_profile (D := U) (p := id) continuousAt_id m)
    ((congrArg (localPull f y m) eb).trans (eq y))
  have nh := (hf 0).base_open.map_nhds_eq y
  change ∀ᶠ u in 𝓝 (a y), Parameter D u (b u)
  rw [← show Filter.map a (𝓝 y) = 𝓝 (a y) from nh]
  apply Filter.eventually_map.mpr
  filter_upwards [he] with t et
  have e : b (a t) = (N t).v m :=
    (localPull_bijective f t m (hf m)).injective (et.trans (eq t).symm)
  change Parameter D (a t) (b (a t))
  rw [e]
  exact (N t).parameter m

end FormalNeighborhoods.CylinderCover
