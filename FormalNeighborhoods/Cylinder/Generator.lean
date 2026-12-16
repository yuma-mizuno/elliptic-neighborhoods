module

public import FormalNeighborhoods.Cylinder.Transition
public import FormalNeighborhoods.Cylinder.Patch

/-!
# A transverse parameter on the punctured cylinder

The top-layer line at first order has a nowhere-vanishing regular section on the punctured
cylinder. Its values generate the kernel of reduction to the boundary.
-/

public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff


variable {D E F : Diagram} {i j k : ℕ}
open LocallyRingedSpace holomorphicStructureSheaf Function.Periodic
variable {d : Data}

variable (e : Quotient.elliptic d ≅ D.obj 0) {w : ℂ} {m : ℕ}

/-- There is a regular family of first-order parameters over the entire punctured cylinder. -/
theorem generator (hD : IsSmoothFormalSurface D) :
    ∃ a : Sections D (base e) 1, (∀ w, w ≠ 0 → Reg D (base e) 1 a w) ∧
      ∀ w, w ≠ 0 → Parameter D (base e w) (a w) := by
  obtain ⟨P⟩ := atlas e hD
  obtain ⟨b⟩ := P.trivializes hD
  have ha i z (hi : z ∈ P.U i) : AnalyticAt ℂ (b.b i) z := by
    have hu : DifferentiableOn ℂ (b.b i) (P.U i) :=
      fun u h ↦ (b.hol i u h.1 h).differentiableWithinAt
    exact hu.analyticAt ((P.isOpen i).mem_nhds hi)
  have hc z (hz : z ≠ 0) : ∃ i, z ∈ P.U i := ⟨base e z,hz,P.mem _⟩
  let s := fun i ↦ term e hD (P.a i) (b.b i)
  have hr i z (hi : z ∈ P.U i) : Reg D (base e) 1 (s i) z :=
    term_reg hD Nat.one_pos hi.1 (((P.isOpen i).eventually_mem hi).mono (P.par i))
      ((P.reg i z hi).pow 1) (ha i z hi)
  have he i j z (hi : z ∈ P.U i) (hj : z ∈ P.U j) : s i z = s j z := by
    refine one_term hD hi.1 (((P.isOpen i).eventually_mem hi).mono (P.par i))
      (P.reg i z hi) (P.reg j z hj) (P.par j z hj) (ha i z hi) (ha j z hj) ?_
    filter_upwards [(P.isOpen i).eventually_mem hi,(P.isOpen j).eventually_mem hj] with u hu hv
    exact b.rel i j u hu.1 hu hv
  obtain ⟨a,hra,ea⟩ := patch P.isOpen hc s hr he
  refine ⟨a,hra,fun z hz ↦ ?_⟩
  obtain ⟨i,hi⟩ := hc z hz
  rw [ea i z hi,show s i z = P.a i z * upTo e hD 1 (b.b i) z by simp [s,term]]
  apply (P.par i z hi).mul_unit
  rw [← isUnit_map_iff (cutTo D (base e z) (Nat.zero_le 1)),upTo_spec,
    value_unit e,scalar_value e hz (ha i z hi)]
  exact b.nz i z hz hi

end FormalNeighborhoods.CylinderCover
