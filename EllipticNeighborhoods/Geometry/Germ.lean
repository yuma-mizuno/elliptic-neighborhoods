module

public import EllipticNeighborhoods.Geometry.Completion
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

/-! Straightening the analytic embedding with the prescribed uniformizing parameter. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Manifold TopologicalSpace
open scoped Manifold ContDiff

variable {d : Data}

theorem Data.proj_localDiffeomorph (d : Data) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω d.proj :=
  TauCeti.isLocalDiffeomorph_addQuotientMk

private theorem postcompose_chart {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
    [IsManifold 𝓘(ℂ, Plane) ω M] {e : OpenPartialHomeomorph M Plane}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Plane) ω M)
    (p : OpenPartialHomeomorph Plane Plane)
    (hp : ContDiffOn ℂ ω p p.source) (hi : ContDiffOn ℂ ω p.symm p.target) :
    e.trans p ∈ IsManifold.maximalAtlas 𝓘(ℂ, Plane) ω M := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contMDiffOn_iff_contDiffOn.mpr hp).comp
      ((contMDiffOn_of_mem_maximalAtlas he).mono fun _ hx ↦ hx.1) fun _ hx ↦ hx.2
  · exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp
      ((contMDiffOn_iff_contDiffOn.mpr hi).mono fun _ hx ↦ hx.1) fun _ hx ↦ hx.2

/-- Straighten the lifted immersion. Undo its source chart in the first component
so the parameter of the resulting patch is the original complex number. -/
theorem patch_cover (S : Surface d) (z : ℂ) : ∃ i : Patch S, z ∈ i.U := by
  have h := TauCeti.isImmersionAt_comp_isLocalDiffeomorphAt (d.proj_localDiffeomorph z)
    (S.ι.isImmersion.isImmersionAt (d.proj z))
  obtain ⟨e⟩ := h.nonempty_complement_continuousLinearEquiv (Q := ℂ)
    (by simp [Plane, Module.finrank_prod])
  have a := h.isImmersionAtOfComplement_complement.trans_F e
  let U : Opens ℂ := ⟨a.domChart.source, a.domChart.open_source⟩
  let L := a.equiv.symm.toHomeomorph.toOpenPartialHomeomorph
  let p := a.domChart.symm.prod (OpenPartialHomeomorph.refl ℂ)
  have hc := postcompose_chart a.codChart_mem_maximalAtlas L
    a.equiv.symm.contDiff.contDiffOn a.equiv.contDiff.contDiffOn
  have he := postcompose_chart hc p
    ((contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas
      a.domChart_mem_maximalAtlas)).prodMap contDiffOn_id)
    ((contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas
      a.domChart_mem_maximalAtlas)).prodMap contDiffOn_id)
  have eq (w : ℂ) (hw : w ∈ U) :
      a.equiv.symm (a.codChart (S.ι (d.proj w))) = (a.domChart w, 0) := by
    have ht : a.domChart w ∈ (a.domChart.extend 𝓘(ℂ)).target := by
      rw [OpenPartialHomeomorph.extend_target]
      exact ⟨a.domChart.map_source hw, _, rfl⟩
    have hh := a.writtenInCharts ht
    change a.codChart (S.ι (d.proj (a.domChart.symm (a.domChart w)))) =
      a.equiv (a.domChart w, 0) at hh
    rw [a.domChart.left_inv hw] at hh
    rw [hh, a.equiv.symm_apply_apply]
  refine ⟨⟨U, _, he, ?_, ?_⟩, a.mem_domChart_source⟩
  · intro w hw
    refine ⟨⟨a.source_subset_preimage_source hw, Set.mem_univ _⟩, ?_⟩
    change a.equiv.symm (a.codChart (S.ι (d.proj w))) ∈ p.source
    rw [eq w hw]
    exact ⟨a.domChart.map_source hw, Set.mem_univ _⟩
  · intro w hw
    change p (a.equiv.symm (a.codChart (S.ι (d.proj w)))) = _
    rw [eq w hw]
    exact Prod.ext (a.domChart.left_inv hw) rfl

end EllipticNeighborhoods
