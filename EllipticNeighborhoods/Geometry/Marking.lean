module

public import EllipticNeighborhoods.Geometry.Germ
public import EllipticNeighborhoods.Geometry.Comparison

/-! Intrinsic normal markings and the local defining equations. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter TopologicalSpace
open scoped Topology Manifold ContDiff

variable {d : Data} {S : Surface d}

theorem Patch.inverse_axis (i : Patch S) {z : ℂ} (hz : z ∈ i.U) :
    i.e.symm (z, 0) = S.ι (d.proj z) := by
  rw [← i.axis z hz, i.e.left_inv (i.src z hz)]

theorem Patch.mdifferentiable (i : Patch S) : i.e.MDifferentiable 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas i.chart).mdifferentiableOn (by simp),
   (contMDiffOn_symm_of_mem_maximalAtlas i.chart).mdifferentiableOn (by simp)⟩

theorem Patch.deriv_axis (i : Patch S) {z : ℂ} (hz : z ∈ i.U) (w : ℂ) :
    mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e (S.ι (d.proj z))
      (mfderiv 𝓘(ℂ) 𝓘(ℂ, Plane) S.ι (d.proj z) w) = (w, 0) := by
  have he : i.e ∘ (S.ι ∘ d.proj) =ᶠ[𝓝 z] (ContinuousLinearMap.inl ℂ ℂ ℂ : ℂ →L[ℂ] Plane) :=
    i.U.isOpen.eventually_mem hz |>.mono fun u hu ↦ i.axis u hu
  have hι := (S.ι.contMDiff (d.proj z)).mdifferentiableAt (by simp)
  have hπ := (d.proj_localDiffeomorph z).mdifferentiableAt (by simp)
  have H := he.mfderiv_eq (I := 𝓘(ℂ)) (I' := 𝓘(ℂ, Plane))
  have hπ' : mfderiv 𝓘(ℂ) 𝓘(ℂ) d.proj z = ContinuousLinearMap.id ℂ ℂ :=
    d.lattice.mfderiv_orbitRelQuotient_mk z
  rw [mfderiv_comp z (i.mdifferentiable.mdifferentiableAt (i.src z hz)) (hι.comp z hπ),
    mfderiv_comp z hι hπ, hπ', mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at H
  exact DFunLike.congr_fun H w

def Patch.vertical (i : Patch S) {z : ℂ} (hz : z ∈ i.U) :
    TangentSpace 𝓘(ℂ, Plane) (S.ι (d.proj z)) :=
  i.inverse_axis hz ▸ mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e.symm (z, 0) (0, 1)

theorem Patch.deriv_vertical (i : Patch S) {z : ℂ} (hz : z ∈ i.U) :
    mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e (S.ι (d.proj z)) (i.vertical hz) = (0, 1) := by
  have ht : (z, 0) ∈ i.e.target := i.axis z hz ▸ i.e.map_source (i.src z hz)
  have aux (x : S.M) (h : i.e.symm (z, 0) = x) :
      mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e x
        (h ▸ mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e.symm (z, 0) (0, 1)) = (0, 1) := by
    subst x
    exact DFunLike.congr_fun (i.mdifferentiable.comp_symm_deriv ht) (0, 1)
  exact aux _ (i.inverse_axis hz)

/-- Decompose the tangent vector in the chart, then kill the horizontal component
in the normal quotient. -/
theorem mark_in_frame (b : Marking S) (i : Patch S) {z : ℂ} (hz : z ∈ i.U)
    (v : TangentSpace 𝓘(ℂ, Plane) (S.ι (d.proj z))) :
    b (d.proj z) z rfl (S.ι.isImmersion.normalClass _ (by simp) v) =
      (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e (S.ι (d.proj z)) v).2 *
        b (d.proj z) z rfl (S.ι.isImmersion.normalClass _ (by simp) (i.vertical hz)) := by
  let D := i.mdifferentiable.mfderiv (i.src z hz)
  let w : Plane := D v
  have e : v = mfderiv 𝓘(ℂ) 𝓘(ℂ, Plane) S.ι (d.proj z) w.1 + w.2 • i.vertical hz := by
    apply D.injective
    rw [map_add, map_smul]
    have h₁ : D (mfderiv 𝓘(ℂ) 𝓘(ℂ, Plane) S.ι (d.proj z) w.1) = (w.1, 0) :=
      i.deriv_axis hz w.1
    have h₂ : D (i.vertical hz) = (0, 1) := i.deriv_vertical hz
    rw [h₁, h₂]
    change w = (w.1, (0 : ℂ)) + w.2 • ((0, 1) : Plane)
    simp
  conv_lhs => rw [e]
  rw [map_add]
  erw [S.ι.isImmersion.normalClass_mfderiv (d.proj z) (by simp) w.1, zero_add,
    map_smul, map_smul]
  rfl

theorem mark_vertical_ne_zero (b : Marking S) (i : Patch S) {z : ℂ} (hz : z ∈ i.U) :
    b (d.proj z) z rfl (S.ι.isImmersion.normalClass _ (by simp) (i.vertical hz)) ≠ 0 := by
  obtain ⟨v, hv⟩ := S.ι.isImmersion.normalClass_surjective (d.proj z) (by simp)
    ((b (d.proj z) z rfl).symm 1)
  have he := mark_in_frame b i hz v
  intro h
  rw [hv, LinearEquiv.apply_symm_apply, h, mul_zero] at he
  exact one_ne_zero he

theorem BoundaryGerm.holMark (g : BoundaryGerm d) : HolMark g.S g.mark := by
  refine ⟨g.equivariant, fun i ↦ ?_⟩
  obtain ⟨f, hf, he⟩ := TauCeti.holomorphicGerms.exists_ofFun_eq (g.c i)
  have hn (z : ℂ) (hz : z ∈ i.U) : f z ≠ 0 := by
    rw [← TauCeti.holomorphicGerms.eval_ofFun z hz f hf, he]
    exact conormal_ne_zero g i hz
  refine ⟨f⁻¹, (hf.inv hn).differentiableOn, fun z hz _ ↦ ?_⟩
  have H := g.differential i z hz (i.vertical hz)
  rw [i.deriv_vertical hz, ← he, TauCeti.holomorphicGerms.eval_ofFun] at H
  exact (inv_eq_of_mul_eq_one_right H.symm)

theorem HolMark.exists_germ {b : Marking S} (hb : HolMark S b)
    (hρ : ∃ ρ : Volume S, Glues S ρ) :
    ∃ g : BoundaryGerm d, ∃ e : g.S = S, e ▸ g.mark = b := by
  choose f hf hval using hb.2
  have h (i : Patch S) (z : ℂ) (hz : z ∈ i.U) :
      f i z = b (d.proj z) z rfl (S.ι.isImmersion.normalClass _ (by simp) (i.vertical hz)) :=
    hval i z hz (i.inverse_axis hz)
  have hn (i : Patch S) (z : ℂ) (hz : z ∈ i.U) : f i z ≠ 0 :=
    (h i z hz) ▸ mark_vertical_ne_zero b i hz
  let c := fun i ↦ TauCeti.holomorphicGerms.ofFun (f i)⁻¹
    (((hf i).analyticOnNhd i.U.isOpen).inv (hn i))
  refine ⟨⟨S, b, hb.1, c, ?_, hρ⟩, rfl, ?_⟩
  intro i z hz v
  dsimp only [c]
  rw [TauCeti.holomorphicGerms.eval_ofFun, Pi.inv_apply, mark_in_frame b i hz v,
    ← h i z hz, mul_left_comm, inv_mul_cancel₀ (hn i z hz), mul_one]
  rfl

/-- The extra holomorphic functions in the bundled germ are recoverable from the
normal marking. The trivialization is still expressed as a family of germs here. -/
theorem marking_iff (b : Marking S) :
    (HolMark S b ∧ ∃ ρ, Glues S ρ) ↔
      ∃ g : BoundaryGerm d, ∃ e : g.S = S, e ▸ g.mark = b := by
  constructor
  · exact fun h ↦ h.1.exists_germ h.2
  · rintro ⟨g, rfl, rfl⟩
    exact ⟨g.holMark, g.trivial⟩

end EllipticNeighborhoods
