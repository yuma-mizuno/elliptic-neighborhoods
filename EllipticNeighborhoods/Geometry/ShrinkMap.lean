module

public import EllipticNeighborhoods.Walls.Uniqueness
public import EllipticNeighborhoods.Geometry.Uniqueness
public import TauCeti.Geometry.Manifold.Complex.InverseFunction
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods.Shrinking

open Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff

variable {d : Data} {r g : BoundaryGerm d} (j : Shrinking r g)


theorem deriv_injective (x : d.E) :
    Function.Injective (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) j.j (r.S.ι x)) := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep x
  change Function.Injective (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) j.j (r.S.ι (d.proj z)))
  let D := mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) j.j (r.S.ι (d.proj z))
  have hk (v) (hv : D v = 0) : v = 0 := by
    have hm := j.marked (d.proj z) z rfl v
    change r.mark _ z rfl _ = g.mark _ z rfl (g.S.ι.isImmersion.normalClass _ (by simp)
      (j.fixes (d.proj z) ▸ D v)) at hm
    have hcast : (j.fixes (d.proj z) ▸ D v :
        TangentSpace 𝓘(ℂ, Plane) (g.S.ι (d.proj z))) = 0 := by
      rw [hv]
      have aux {a b : g.S.M} (h : a = b) :
          (h ▸ (0 : TangentSpace 𝓘(ℂ, Plane) a) : TangentSpace 𝓘(ℂ, Plane) b) = 0 := by
        subst b
        rfl
      exact aux _
    rw [hcast, map_zero, map_zero, map_eq_zero_iff _ (LinearEquiv.injective _)] at hm
    obtain ⟨w, hw⟩ := (r.S.ι.isImmersion.normalClass_eq_zero_iff _ (by simp) _).mp hm
    have he : mfderiv 𝓘(ℂ) 𝓘(ℂ, Plane) (j.j ∘ r.S.ι) (d.proj z) w = 0 := by
      rw [mfderiv_comp _ (j.analytic.mdifferentiable (by simp) _)
        (r.S.ι.contMDiff.mdifferentiable (by simp) _)]
      exact (congrArg D hw).trans hv
    have he' : j.j ∘ r.S.ι = g.S.ι := funext j.fixes
    rw [he'] at he
    obtain ⟨i,hi⟩ := patch_cover g.S z
    have e := i.deriv_axis hi w
    rw [he, map_zero] at e
    have hw0 : w = 0 := (congrArg Prod.fst e).symm
    rw [← hw, hw0, map_zero]
  intro v w h
  exact sub_eq_zero.mp (hk (v-w) ((map_sub D v w).trans (sub_eq_zero.mpr h)))

theorem local_diffeo (x : d.E) :
    IsLocalDiffeomorphAt 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω j.j (r.S.ι x) := by
  apply (j.analytic.mdifferentiable (by simp)).mdifferentiableOn.isLocalDiffeomorphAt_of_bijective_mfderiv
    Filter.univ_mem
  let D := mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) j.j (r.S.ι x)
  exact ⟨j.deriv_injective x,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) rfl).mp
      (j.deriv_injective x)⟩

def e : OpenPartialHomeomorph r.S.M g.S.M := by
  let _ : Nonempty r.S.M := ⟨r.S.ι (d.proj 0)⟩
  exact (j.embedding.toOpenPartialHomeomorph j.j).restr
    {x | IsLocalDiffeomorphAt 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω j.j x}

theorem e_apply (x : r.S.M) : j.e x = j.j x := rfl

theorem src (x : d.E) : r.S.ι x ∈ j.e.source :=
  ⟨Set.mem_univ _, mem_interior_iff_mem_nhds.mpr (j.local_diffeo x).eventually⟩

theorem tgt (x : d.E) : g.S.ι x ∈ j.e.target :=
  j.fixes x ▸ j.e.map_source (j.src x)

theorem inv_fixes (x : d.E) : j.e.symm (g.S.ι x) = r.S.ι x := by
  rw [← j.fixes x]
  exact j.e.left_inv (j.src x)

theorem inv_analytic :
    ContMDiffOn 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω j.e.symm j.e.target := by
  intro y hy
  have ht := j.e.map_target hy
  have hd : IsLocalDiffeomorphAt 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω j.j (j.e.symm y) :=
    interior_subset ht.2
  have hi := hd.contMDiffAt_localInverse
  have he := hd.localInverse_eventuallyEq_right
  have eq : j.j (j.e.symm y) = y := j.e.right_inv hy
  rw [eq] at hi he
  apply ContMDiffAt.contMDiffWithinAt
  apply hi.congr_of_eventuallyEq
  filter_upwards [he, j.e.open_target.mem_nhds hy] with w hw hw'
  exact j.embedding.injective ((j.e.right_inv hw').trans hw.symm)


/-- A chart of the smaller representative, viewed on the larger one. -/
def up (i : r.Chart) : g.Chart where
  U := i.U
  e := j.e.symm.trans i.e
  chart := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas i.chart).comp
        (j.inv_analytic.mono fun _ hx ↦ hx.1) fun _ hx ↦ hx.2
    · exact (j.analytic.contMDiffOn (s := Set.univ)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas i.chart).mono fun _ hx ↦ hx.1)
        (fun _ _ ↦ Set.mem_univ _)
  src z hz := ⟨j.tgt _, by
    change j.e.symm (g.S.ι _) ∈ i.e.source
    rw [j.inv_fixes]
    exact i.src z hz⟩
  axis z hz := by
    change i.e (j.e.symm (g.S.ι _)) = _
    rw [j.inv_fixes, i.axis z hz]

theorem up_comp (i : r.Chart) (x : d.E) :
    (j.up i).e ∘ j.j =ᶠ[𝓝 (r.S.ι x)] i.e :=
  (j.e.eventually_left_inverse (j.src x)).mono fun _ h ↦ congrArg i.e h

theorem up_change (i k : r.Chart) {z : ℂ} (hi : z ∈ i.U) :
    change (j.up i) (j.up k) =ᶠ[𝓝 (z,0)] change i k := by
  have hc := (i.e.symm.continuousAt (i.axis_target hi)).tendsto
  rw [i.inverse_axis hi] at hc
  exact (hc.eventually (j.up_comp k _)).mono fun _ h ↦ h

theorem up_mark (i : r.Chart) {z : ℂ} (hi : z ∈ i.U) :
    TauCeti.holomorphicGerms.eval z hi (g.c (j.up i)) =
      TauCeti.holomorphicGerms.eval z hi (r.c i) := by
  let v := i.vertical hi
  let x := d.proj z
  have h := (j.up_comp i x).mfderiv_eq (I := 𝓘(ℂ, Plane)) (I' := 𝓘(ℂ, Plane))
  have hs : j.j (r.S.ι x) ∈ (j.up i).e.source := by rw [j.fixes]; exact (j.up i).src z hi
  rw [mfderiv_comp _ ((j.up i).mdifferentiable.mdifferentiableAt hs)
    (j.analytic.mdifferentiable (by simp) _)] at h
  have hu := DFunLike.congr_fun h v
  let w := mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) j.j (r.S.ι x) v
  have ht (y : g.S.M) (e : y = g.S.ι x) (t : TangentSpace 𝓘(ℂ, Plane) y) :
      mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) (j.up i).e (g.S.ι x)
        (e ▸ t : TangentSpace 𝓘(ℂ, Plane) (g.S.ι x)) =
      mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) (j.up i).e y t := by subst y; rfl
  have he := (ht _ (j.fixes x) w).trans hu
  have h₂ := congrArg Prod.snd he
  change (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) (j.up i).e (g.S.ι (d.proj z)) _).2 =
    (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e (r.S.ι (d.proj z)) v).2 at h₂
  rw [g.differential _ _ hi, r.differential _ _ hi, j.marked] at h₂
  exact mul_right_cancel₀ (by
    rw [← j.marked]
    exact mark_vertical_ne_zero r.mark i hi) h₂


def volume (Ω : Volume g.S) : Volume r.S := fun i ↦ Ω (j.up i)

variable {Ω : Volume g.S} {Ω' : Volume r.S}

theorem normalized (hΩ : Normalized g Ω) : Normalized r (j.volume Ω) := by
  refine ⟨?_,fun i ↦ hΩ.2 (j.up i)⟩
  intro i k l z hi hk
  have he := j.up_change i k hi
  filter_upwards [hΩ.1 (j.up i) (j.up k) l z hi hk, eventually_eventually_nhds.mpr he]
    with p hp he'
  change change (j.up i) (j.up k) =ᶠ[𝓝 p] change i k at he'
  unfold jac at hp ⊢
  rw [he'.fderiv_eq, he'.eq_of_nhds] at hp
  exact hp

theorem localStandard {h : Walls d} {μ : ℝ} {B : g.Chart → ChartMap}
    (b : LocalStandard g Ω h μ B) : LocalStandard r (j.volume Ω) h μ (B ∘ j.up) := by
  constructor
  · intro i
    have e := b.1 (j.up i)
    refine ⟨e.1,e.2.1,fun z hz ↦ ?_,e.2.2.2⟩
    rw [← j.up_mark i hz]
    exact e.2.2.1 z hz
  · intro M
    obtain ⟨ss,hs,hb⟩ := b.2 M
    refine ⟨ss,hs,?_⟩
    intro i k a n z hi hk
    have he (F : Series) : Series.sameAt z (alongTransition (change i k) F)
        (alongTransition (change (j.up i) (j.up k)) F) := by
      intro m
      have ha (p : Plane → ℂ) : Series.sameAt z (Series.jet (p ∘ change i k))
          (Series.jet (p ∘ change (j.up i) (j.up k))) :=
        Series.jet_congr ((j.up_change i k hi).symm.mono fun _ e ↦ congrArg p e)
      exact Series.AgreeBelow.pull (m := m+1) (Nat.succ_pos m) (fun l _ ↦ ha Prod.fst l)
        (fun l _ ↦ ha Prod.snd l) F m (Nat.lt_succ_self _)
    have h₀ := hb (j.up i) (j.up k) a n z hi hk
    exact ⟨fun m hm ↦ (he _ m).trans (h₀.1 m hm),fun m hm ↦ (he _ m).trans (h₀.2 m hm)⟩

include j in
theorem presents_iff (hΩ : Normalized g Ω) (hΩ' : Normalized r Ω')
    (h : Walls d) (μ : ℝ) : Presents g Ω h μ ↔ Presents r Ω' h μ := by
  rw [normalizedOmega_unique hΩ' (j.normalized hΩ)]
  have push {k : Walls d} : Presents g Ω k μ → Presents r (j.volume Ω) k μ := by
    rintro ⟨B,hB⟩
    exact ⟨_,j.localStandard hB⟩
  refine ⟨push,fun hr ↦ ?_⟩
  obtain ⟨k,hk⟩ := normalPresentation hΩ μ
  rw [(existsUnique_presents (j.normalized hΩ) μ).unique hr (push hk)]
  exact hk

end EllipticNeighborhoods.Shrinking
