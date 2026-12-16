module

public import FormalNeighborhoods.Cylinder.Term
public import FormalNeighborhoods.Cylinder.Uniform

/-!
# The transverse transition cocycle

Local first-order parameters define a nowhere-zero holomorphic transition cocycle by their
ratios. A frame for this cocycle combines the local generators into a transverse parameter over
the punctured cylinder.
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

variable (e : Quotient.elliptic d ≅ D.obj 0) {w : ℂ} {m : ℕ}

/-- A family of neighborhoods of boundary points with regular local transverse generators. -/
structure Atlas where
  V : stage D 0 → Set (stage D 0)
  ho : ∀ i, IsOpen (V i)
  mem : ∀ i, i ∈ V i
  a : stage D 0 → Sections D (base e) 1
  reg : ∀ i u, u ∈ overOpen e (V i) → Reg D (base e) 1 (a i) u
  par : ∀ i u, u ∈ overOpen e (V i) → Parameter D (base e u) (a i u)

theorem atlas (hD : IsSmoothFormalSurface D) : Nonempty (Atlas e) := by
  choose b hb eb using fun x ↦ local_parameter hD x 1
  have hc (i : stage D 0) := (hb i).eventually.and (eb i)
  choose V hV ho hi using fun i ↦ mem_nhds_iff.mp (hc i)
  exact ⟨⟨V,ho,hi,fun i u ↦ b i (base e u),
    fun i u h ↦ (hV i h.2).1.comp (base_cont e h.1),
    fun i u h ↦ (hV i h.2).2⟩⟩

namespace Atlas
variable {e} (P : Atlas e) (hD : IsSmoothFormalSurface D)
/-- The upstairs chart of the atlas over a neighborhood in the reduced elliptic boundary. -/
abbrev U (i : stage D 0) := overOpen e (P.V i)
theorem isOpen (i : stage D 0) : IsOpen (P.U i) := overOpen_open e (P.ho i)

theorem div {i j : stage D 0} (hi : w ∈ P.U i) (hj : w ∈ P.U j) :
    P.a i w ^ 1 ∣ P.a j w := by
  rw [pow_one]
  exact ((P.par i w hi) _).mp (P.par j w hj).vanishes

include hD in
theorem ratio_nonzero {i j : stage D 0} (hi : w ∈ P.U i) (hj : w ∈ P.U j) :
    ratio e (P.a i) (P.a j) w ≠ 0 := by
  obtain ⟨b,hb⟩ := P.div hi hj
  rw [ratio_eq hD Nat.one_pos (P.par i w hi) hb,← value_unit, isUnit_map_iff]
  rw [pow_one] at hb
  exact ((P.par i w hi).mul_iff hD Nat.one_pos _).mp (hb ▸ P.par j w hj)

include hD in
theorem ratio_comp {i j k : stage D 0}
    (hi : w ∈ P.U i) (hj : w ∈ P.U j) (hk : w ∈ P.U k) :
    ratio e (P.a i) (P.a j) w * ratio e (P.a j) (P.a k) w =
      ratio e (P.a i) (P.a k) w := by
  obtain ⟨b,hb⟩ := P.div hi hj
  obtain ⟨c,hc⟩ := P.div hj hk
  have he : P.a k w = P.a i w ^ 1 * (b*c) := by rw [hc,pow_one,hb,mul_assoc]
  rw [ratio_eq hD Nat.one_pos (P.par i w hi) hb,ratio_eq hD Nat.one_pos (P.par j w hj) hc,
    ratio_eq hD Nat.one_pos (P.par i w hi) he,map_mul,map_mul]

/-- The multiplicative transition cocycle of first-order parameters on the punctured cylinder. -/
def transition : Cocycle (stage D 0) where
  U := P.U
  isOpen := P.isOpen
  c i j := ratio e (P.a i) (P.a j)
  hol i j _ hi hj := ratio_hol hD Nat.one_pos hi.1
    (((P.isOpen i).eventually_mem hi).mono (P.par i)) (P.reg i _ hi) (P.reg j _ hj) (P.div hi hj)
  nz _ _ _ := P.ratio_nonzero hD
  comp _ _ _ _ := P.ratio_comp hD

/-- The first-order transverse transition cocycle admits a frame on the punctured cylinder. -/
theorem trivializes : (P.transition hD).TrivialOn {w | w ≠ 0} := by
  obtain ⟨r,hr,h⟩ := uniform_cover e P.ho (fun x ↦ ⟨x,P.mem x⟩)
  apply Cocycle.punctured (C := P.transition hD) hr (fun z hz ↦ ⟨base e z,hz,P.mem _⟩)
  intro z
  obtain ⟨i,hi⟩ := h z
  exact ((P.transition hD).pull.local_frame i).mono hi

end Atlas
end FormalNeighborhoods.CylinderCover
