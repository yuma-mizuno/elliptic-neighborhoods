module

public import FormalNeighborhoods.Cylinder.Reduced

/-!
# Presentations of cylinder stalks

Evaluation of ambient germs in the cylinder coordinates is surjective, with kernel given by the
normal power at each stage. The resulting models respect complex constants and the marked
boundary.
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
variable {e : Quotient.elliptic d ≅ D.obj 0}
namespace Coordinates
variable (C : Coordinates e) (hD : IsSmoothFormalSurface D)

theorem surj_zero (z : ℂ) : Function.Surjective (C.map hD z 0) := by
  intro b
  obtain ⟨a,ha⟩ := restrictHyperplane_surjective z 0 (chart e z b)
  exact ⟨a,(chart e z).injective ((DFunLike.congr_fun (C.chart_eq hD z) a).trans ha)⟩

theorem ker_zero (z : ℂ) (a : O z) :
    C.map hD z 0 a = 0 ↔ transverse z ∣ a := by
  rw [← restrict_zero,← C.chart_eq hD z,RingHom.comp_apply]
  exact ((chart e z).map_eq_zero_iff).symm

/-- Evaluation in cylinder coordinates maps ambient germs onto the stalk of each thickening. -/
theorem onto (z : ℂ) (m : ℕ) : Function.Surjective (C.map hD z m) := by
  induction m with
  | zero => exact C.surj_zero hD z
  | succ m ih =>
    intro b
    have hz : q z ≠ 0 := qParam_ne_zero z
    let x := base e (q z)
    let T := C.T.s (m+1) (q z)
    obtain ⟨a,ha⟩ := ih (cutTo D x (Nat.le_succ m) b)
    have hd : T ^ (m+1) ∣ b - C.map hD z (m+1) a := by
      rw [← (C.par (m+1) _ hz).top hD (Nat.succ_pos m) (i := m) rfl, map_sub,
        C.map_cut,ha,sub_self]
    obtain ⟨c,hc⟩ := hd
    obtain ⟨u,hu⟩ := C.surj_zero hD z (cutTo D x (Nat.zero_le (m+1)) c)
    refine ⟨a + transverse z ^ (m+1) * u,?_⟩
    rw [map_add,map_mul,map_pow,C.map_vert,← eq_sub_iff_add_eq',hc,
      (C.par (m+1) _ hz).coefficient_unique hD (Nat.succ_pos m),C.map_cut,hu]

/-- A germ is killed by cylinder evaluation at order `m` precisely when divisible by the transverse
coordinate to order `m+1`. -/
theorem kernel (z : ℂ) (m : ℕ) (a : O z) :
    C.map hD z m a = 0 ↔ transverse z ^ (m+1) ∣ a := by
  induction m with
  | zero => rw [pow_one,C.ker_zero]
  | succ m ih =>
    have hz : q z ≠ 0 := qParam_ne_zero z
    have key (b : O z) : C.map hD z (m+1) (transverse z ^ (m+1) * b) = 0 ↔ transverse z ∣ b := by
      rw [map_mul,map_pow,C.map_vert,
        (C.par (m+1) _ hz).annihilator hD (Nat.succ_pos m),C.map_cut,C.ker_zero]
    constructor
    · intro h
      have ha := congrArg (cutTo D (base e (q z)) (Nat.le_succ m)) h
      rw [C.map_cut,map_zero] at ha
      obtain ⟨b,hb⟩ := ih.mp ha
      rw [hb] at h ⊢
      rw [pow_succ]
      exact mul_dvd_mul_left _ ((key b).mp h)
    · rintro ⟨b,rfl⟩
      rw [pow_succ,mul_assoc,key]
      exact dvd_mul_right _ _

/-- The marked stalk model determined by the cylinder coordinates at an additive base point. -/
def model (z : ℂ) : MarkedModel D (base e (q z)) z where
  proj := C.map hD z
  surj := C.onto hD z
  ker := C.kernel hD z
  compat := C.map_cut hD z
  const := C.map_const hD z

end Coordinates
end FormalNeighborhoods.CylinderCover
