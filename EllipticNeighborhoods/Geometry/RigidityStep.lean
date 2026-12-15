module

public import EllipticNeighborhoods.Geometry.Coordinates

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter TopologicalSpace Series
open scoped Topology ContDiff Manifold

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {p q : Candidate g}
  {W : Opens d.E} {z : ℂ} {m : ℕ}


namespace Rigidity

variable (hp : IsHarmonic g Ω p) (hq : IsHarmonic g Ω q)
include hp hq

theorem kernel_difference (i : g.Chart) (hz : z ∈ i.U)
    (hA : EqBelow m (readGlobal p.A) (readGlobal q.A))
    (hZ : ∀ w ∈ i.U, AgreeBelow w m (p.Z i) (q.Z i)) :
    normalD d.τ (coeff m (p.Z i) - coeff m (q.Z i)) z =
      -(m : ℂ) * (coeff m (readGlobal p.A) - coeff m (readGlobal q.A)) z := by
  have ha : AgreeBelow z m (readGlobal p.A) (readGlobal q.A) :=
    fun k hk ↦ congrFun (hA k hk) z
  have hz' : z ∈ lifts d i.image := i.mapsTo hz
  have he := congrArg₂ (· - ·) ((hp.kernel i.baseSection).2 z hz' m)
    ((hq.kernel i.baseSection).2 z hz' m)
  change coeff m (kernelOp d (readGlobal p.A) (p.Z i)) z -
    coeff m (kernelOp d (readGlobal q.A) (q.Z i)) z = _ at he
  rw [kernelOp, kernelOp, map_add, map_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm,
    coeff_mul_diff ha.euler (AgreeBelow.nabla d hz hZ), hp.nabla_Z_zero i hz,
    coeff_euler, coeff_euler, coeff_euler, D, D, coeff_mk, coeff_mk] at he
  simp only [Pi.mul_apply, Pi.natCast_apply, Nat.cast_zero, Pi.zero_apply, zero_mul, mul_one, add_zero,
    sub_self] at he
  have h₁ := (hp.smooth i.baseSection m hz').differentiableAt (by simp)
  have h₂ := (hq.smooth i.baseSection m hz').differentiableAt (by simp)
  change DifferentiableAt ℝ (coeff m (p.Z i)) z at h₁
  change DifferentiableAt ℝ (coeff m (q.Z i)) z at h₂
  rw [normalD, TauCeti.conjWirtingerDeriv_sub h₁ h₂,
    show ∀ f g : ℂ → ℂ, (TauCeti.conjWirtingerDeriv f z - TauCeti.conjWirtingerDeriv g z) 1 =
      TauCeti.conjWirtingerDeriv f z 1 - TauCeti.conjWirtingerDeriv g z 1 from fun _ _ ↦ rfl,
    mul_sub, Pi.sub_apply]
  unfold normalD at he
  linear_combination he

theorem nabla_difference (m : ℕ) (z : ℂ) :
    normalNabla d m (coeff m (readGlobal p.A) - coeff m (readGlobal q.A)) z = 0 := by
  have h₁ := (smooth_readGlobal p.A m).differentiable (by simp) z
  have h₂ := (smooth_readGlobal q.A m).differentiable (by simp) z
  rw [normalNabla, TauCeti.wirtingerDeriv_sub h₁ h₂,
    show ∀ f g : ℂ → ℂ, (TauCeti.wirtingerDeriv f z - TauCeti.wirtingerDeriv g z) 1 =
      TauCeti.wirtingerDeriv f z 1 - TauCeti.wirtingerDeriv g z 1 from fun _ _ ↦ rfl,
    Pi.sub_apply, mul_sub, ← add_sub_add_comm, ← normalNabla, ← normalNabla,
    ← coeff_nabla, ← coeff_nabla, hp.harmonic, hq.harmonic, sub_self]

theorem fiber_step (hΩ : Normalized g Ω) (i : g.Chart) (hz : z ∈ i.U) (hm : 0 < m)
    (hZ : ∀ w ∈ i.U, AgreeBelow w (m+1) (p.Z i) (q.Z i))
    (hT : ∀ w ∈ i.U, AgreeBelow w (m+1) (p.T i) (q.T i))
    (hu : AgreeBelow z (m+1) (p.unit Ω i) (q.unit Ω i)) :
    coeff (m+1) (p.T i) z = coeff (m+1) (q.T i) z := by
  let c : Series := C (fun w ↦ TauCeti.thetaConnectionForm d.n d.τ w)
  have hR (w) (hw : w ∈ i.U) : AgreeBelow w m (p.R i) (q.R i) := by
    intro k hk
    rw [Candidate.coeff_R, Candidate.coeff_R, hT w hw _ (by omega)]
  have he := congrArg₂ (· - ·) ((hp.chart i).2.1 z hz m) ((hq.chart i).2.1 z hz m)
  have hl := (hR z hz).add (hR z hz).euler
  have hc : AgreeBelow z m c c := fun _ _ ↦ rfl
  have hr := (AgreeBelow.nabla d hz hR).sub (hc.mul (hR z hz))
  have hn := AgreeBelow.nabla d hz hZ
  have hnm := hn.mono (Nat.le_succ m)
  have hem := (hZ z hz).euler.mono (Nat.le_succ m)
  have hm' := Nat.lt_succ_self m
  rw [coeff_mul_diff (hu.mono (Nat.le_succ m)) ((hl.mul hnm).sub (hr.mul hem)),
    hq.unit_zero hΩ i hz, hu m hm', sub_self, zero_mul, one_mul, zero_add,
    map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm,
    coeff_mul_diff hl hnm, coeff_mul_diff hr hem, hp.nabla_Z_zero i hz,
    hn m hm', (hZ z hz).euler m hm'] at he
  simp only [map_add, Pi.add_apply, sub_self, mul_zero, add_zero, mul_one, coeff_euler,
    Pi.mul_apply, Pi.natCast_apply, Nat.cast_zero, Pi.zero_apply, zero_mul, sub_zero] at he
  rw [← Candidate.coeff_R, ← Candidate.coeff_R]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (m : ℂ) * (coeff m (p.R i) z - coeff m (q.R i) z) = 0 by
    linear_combination he)).resolve_left
  exact_mod_cast hm.ne'

end Rigidity
end EllipticNeighborhoods
