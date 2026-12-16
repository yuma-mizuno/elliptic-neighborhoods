module

public import FormalNeighborhoods.Cylinder.Generator

/-!
# Powers of a first-order frame

The highest power of a local transverse parameter depends only on its first-order reduction. A
global first-order frame on the punctured cylinder therefore supplies a basis of each top layer.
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


variable {m : ℕ} {x : stage D 0}

theorem power_independent (hD : IsSmoothFormalSurface D) (hm : 1 ≤ m)
    {a b : Fiber D x m} (ha : Parameter D x a)
    (he : cutTo D x hm a = cutTo D x hm b) : a^m = b^m := by
  obtain ⟨_,⟨M⟩⟩ := Model.exists_model hD x
  obtain ⟨c,hc,rfl⟩ := M.v_associated hm ha
  have hb : cutTo D x (Nat.zero_le m) b = 0 := by
    rw [← cutTo_trans D x (Nat.zero_le 1) hm,RingHom.comp_apply,← he,
      ← RingHom.comp_apply,cutTo_trans,ha.vanishes]
  obtain ⟨u,rfl⟩ := (M.parameter m _).mp hb
  rw [map_mul,map_mul,M.v_cut] at he
  have h := ((M.parameter 1).coefficient_unique hD Nat.one_pos
    (cutTo D x hm c) (cutTo D x hm u)).mp (by rwa [pow_one])
  rw [← RingHom.comp_apply,← RingHom.comp_apply,cutTo_trans] at h
  rw [mul_pow,mul_pow,(M.parameter m).coefficient_unique hD hm,map_pow,map_pow,h]

variable {e : Quotient.elliptic d ≅ D.obj 0}

/-- A regular family of parameters and regular top powers giving a basis of the highest nilpotent
layer. -/
structure BasisPower (e : Quotient.elliptic d ≅ D.obj 0) (m : ℕ) where
  a : Sections D (base e) m
  par : ∀ w, w ≠ 0 → Parameter D (base e w) (a w)
  reg : ∀ w, w ≠ 0 → Reg D (base e) m (a^m) w

/-- A smooth formal surface with a marked elliptic boundary admits this regular top-layer basis in
every positive order. -/
theorem basisPower (hD : IsSmoothFormalSurface D) (e : Quotient.elliptic d ≅ D.obj 0)
    (hm : 1 ≤ m) : Nonempty (BasisPower e m) := by
  obtain ⟨v,hv,pv⟩ := generator e hD
  choose a ha using fun t ↦ cut_surj hD (base e t) hm (v t)
  have pa t (ht : t ≠ 0) : Parameter D (base e t) (a t) := by
    apply Parameter.lift hD hm Nat.one_pos
    rw [ha]
    exact pv t ht
  refine ⟨⟨a,pa,fun w hw ↦ ?_⟩⟩
  obtain ⟨b,hb,eb⟩ := lift_reg hD (base_cont e hw) hm (hv w hw)
  apply (hb.pow m).congr
  filter_upwards [eb,eventually_ne_nhds hw] with t et nt
  exact (power_independent hD hm (pa t nt) ((ha t).trans et.symm)).symm

end FormalNeighborhoods.CylinderCover
