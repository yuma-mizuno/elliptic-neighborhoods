module

public import FormalNeighborhoods.Cylinder.Base

/-!
# Uniform covers on the additive cylinder

Compact representatives for the elliptic lattice give a positive radius such that every ball of
that radius in the additive plane lies in one pulled-back chart.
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


theorem compact_reps (d : Data) : ∃ K : Set ℂ, IsCompact K ∧
    ∀ z, ∃ l, d.shift l z ∈ K := by
  let f (x : ℝ × ℝ) : ℂ := x.1 + (x.2 : ℂ) * d.τ
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨_, ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image hf,fun z ↦ ?_⟩
  let y := z.im / d.τ.im
  let x := z.re - y*d.τ.re
  refine ⟨(-⌊x⌋,-⌊y⌋),(x-⌊x⌋,y-⌊y⌋),⟨⟨sub_nonneg.mpr (Int.floor_le _),?_⟩,
    ⟨sub_nonneg.mpr (Int.floor_le _),?_⟩⟩,?_⟩
  · linarith [Int.lt_floor_add_one x]
  · linarith [Int.lt_floor_add_one y]
  · have hy : y*d.τ.im = z.im := div_mul_cancel₀ _ d.hτ.ne'
    apply Complex.ext <;> simp [f,Data.shift,x] <;> unfold Int.fract <;> linarith

variable (e : Quotient.elliptic d ≅ D.obj 0)

/-- The preimage of a boundary open set in the punctured multiplicative plane. -/
def overOpen (V : Set (stage D 0)) := {w : ℂ | w ≠ 0 ∧ base e w ∈ V}

theorem overOpen_open {V : Set (stage D 0)} (hV : IsOpen V) : IsOpen (overOpen e V) :=
  isOpen_iff_mem_nhds.mpr fun _ h ↦ (eventually_ne_nhds h.1).and
    ((base_cont e h.1).eventually (hV.eventually_mem h.2))

/-- An open cover of the elliptic boundary pulls back to a cover containing all additive balls of
some fixed positive radius. -/
theorem uniform_cover {ι : Type*} {V : ι → Set (stage D 0)}
    (ho : ∀ i, IsOpen (V i)) (hc : ∀ x, ∃ i, x ∈ V i) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ∃ i, Metric.ball z (3*r) ⊆ q ⁻¹' overOpen e (V i) := by
  obtain ⟨K,hK,hs⟩ := compact_reps d
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric hK
    (fun i ↦ (overOpen_open e (ho i)).preimage continuous_qParam)
    (fun z _ ↦ by
      obtain ⟨i,hi⟩ := hc (base e (q z))
      exact mem_iUnion.mpr ⟨i,qParam_ne_zero z,hi⟩)
  refine ⟨δ/3,by positivity,fun z ↦ ?_⟩
  obtain ⟨l,hl⟩ := hs z
  obtain ⟨i,hi⟩ := h _ hl
  refine ⟨i,fun t ht ↦ ⟨qParam_ne_zero t,?_⟩⟩
  have hd : d.shift l t ∈ Metric.ball (d.shift l z) δ := by
    simpa [Data.shift,show 3*(δ/3) = δ by ring] using ht
  have he : base e (q (d.shift l t)) = base e (q t) := by
    rw [base,base,torus_q,torus_q,Quotient.proj_shift]
  rw [← he]
  exact (hi hd).2

end FormalNeighborhoods.CylinderCover
