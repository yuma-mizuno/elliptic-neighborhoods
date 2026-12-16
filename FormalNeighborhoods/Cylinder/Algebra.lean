module

public import FormalNeighborhoods.Cylinder.Comparison

/-!
# Parameters in the local rings of a thickening

A parameter generates the kernel of reduction to the boundary. The local model identifies its
powers and annihilators and determines when a parameter survives or lifts through the
filtration.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff


variable {D E F : Diagram} {i j k : ℕ}

/-- A generator of the ideal of the reduced boundary. -/
def Parameter (D : Diagram) (x : stage D 0) {m : ℕ} (v : Fiber D x m) : Prop :=
  ∀ a, cutTo D x (Nat.zero_le m) a = 0 ↔ v ∣ a

variable {x : stage D 0} {z : ℂ} {m : ℕ}

/-- Stalk restriction to any lower thickening is a local ring homomorphism. -/
instance cut_local (D : Diagram) (x : stage D 0) (h : i ≤ j) :
    IsLocalHom (cutTo D x h) := pull_local _ _

namespace Model
variable (M : Model D x z)

/-- The normal parameter of the chosen local model at the given thickening order. -/
def v (m : ℕ) := M.proj m (transverse z)

theorem v_cut (h : i ≤ j) : cutTo D x h (M.v j) = M.v i := M.compat h _

theorem v_kernel (h : i ≤ j) (a : Fiber D x j) :
    cutTo D x h a = 0 ↔ M.v j ^ (i+1) ∣ a := by
  obtain ⟨b,rfl⟩ := M.surj j a
  rw [M.compat,M.ker,v,← map_pow]
  constructor
  · exact map_dvd (M.proj j)
  · rintro ⟨c,hc⟩
    obtain ⟨t,rfl⟩ := M.surj j c
    rw [← map_mul,← sub_eq_zero,← map_sub,M.ker] at hc
    exact (dvd_sub_left (dvd_mul_right _ _)).mp ((pow_dvd_pow _ (Nat.succ_le_succ h)).trans hc)

/-- The transverse coordinate of a local formal-plane model generates the reduction kernel. -/
theorem parameter (m : ℕ) : Parameter D x (M.v m) := by
  intro a
  simpa only [zero_add,pow_one] using M.v_kernel (Nat.zero_le m) a

theorem v_annihilator (a : Fiber D x m) :
    M.v m ^ m * a = 0 ↔ cutTo D x (Nat.zero_le m) a = 0 := by
  obtain ⟨b,rfl⟩ := M.surj m a
  rw [M.compat,v,← map_pow,← map_mul,M.ker,M.ker,pow_one,pow_succ]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ (transverse_ne _))

theorem v_top_ne (m : ℕ) : M.v m ^ m ≠ 0 := by
  have he := (M.v_annihilator (1 : Fiber D x m)).not
  have := (stage D 0).isLocalRing (point D x 0)
  simpa using he.mpr (by simp)

theorem v_associated {a : Fiber D x m} (hm : 0 < m) (ha : Parameter D x a) :
    ∃ b : Fiber D x m, IsUnit b ∧ a = M.v m * b := by
  obtain ⟨b,hb⟩ := (M.parameter m a).mp ((ha a).mpr (dvd_refl _))
  obtain ⟨c,hc⟩ := (ha (M.v m)).mp ((M.parameter m _).mpr (dvd_refl _))
  refine ⟨b,?_,hb⟩
  have hu : M.v m * (1 - b*c) = 0 := by rw [mul_sub,mul_one,← mul_assoc,← hb,← hc,sub_self]
  have hv : M.v m ^ m * (1-b*c) = 0 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ,mul_assoc,hu,mul_zero]
  have he := (M.v_annihilator _).mp hv
  rw [map_sub,map_one,map_mul,sub_eq_zero] at he
  exact (isUnit_map_iff (cutTo D x (Nat.zero_le m)) b).mp (isUnit_iff_exists_inv.mpr ⟨_,he.symm⟩)

end Model

theorem cut_surj (hD : IsSmoothFormalSurface D) (x : stage D 0) (h : i ≤ j) :
    Function.Surjective (cutTo D x h) := by
  obtain ⟨_,⟨M⟩⟩ := Model.exists_model hD x
  intro u
  obtain ⟨a,rfl⟩ := M.surj i u
  exact ⟨M.proj j a,M.compat h a⟩

namespace Parameter
variable {a : Fiber D x m}

theorem vanishes (ha : Parameter D x a) : cutTo D x (Nat.zero_le m) a = 0 :=
  (ha a).mpr (dvd_refl _)

theorem mul_unit (ha : Parameter D x a) {b : Fiber D x m} (hb : IsUnit b) :
    Parameter D x (a*b) := fun c ↦ (ha c).trans (associated_mul_unit_right _ _ hb).dvd_iff_dvd_left

/-- An element is a parameter if its image at a positive lower order is a parameter. -/
theorem lift (hD : IsSmoothFormalSurface D) (h : i ≤ m) (hi : 0 < i)
    (ha : Parameter D x (cutTo D x h a)) : Parameter D x a := by
  obtain ⟨_,⟨M⟩⟩ := Model.exists_model hD x
  have hv := ha.vanishes
  rw [← RingHom.comp_apply,cutTo_trans] at hv
  obtain ⟨b,hb⟩ := (M.parameter m a).mp hv
  have he : cutTo D x h a ∣ M.v i :=
    (ha (M.v i)).mp (M.parameter i).vanishes
  obtain ⟨c,hc⟩ := he
  symm at hc
  rw [hb,map_mul,M.v_cut,mul_assoc] at hc
  have e := (M.v_annihilator (cutTo D x h b*c-1)).mp (by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [pow_succ,mul_assoc,mul_sub,hc,mul_one,sub_self,mul_zero])
  rw [map_sub,map_mul,map_one,sub_eq_zero,← RingHom.comp_apply,cutTo_trans] at e
  rw [hb]
  exact (M.parameter m).mul_unit ((isUnit_map_iff (cutTo D x (Nat.zero_le m)) b).mp
    (isUnit_iff_exists_inv.mpr ⟨_,e⟩))

end Parameter
end FormalNeighborhoods.CylinderCover
