module

public import FormalNeighborhoods.Completion.Frame.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The inverse frame satisfies C' = C R, including the row of constants. -/

public section
noncomputable section
namespace FormalNeighborhoods
open Completion Filter
open scoped Topology
variable {n r j : ℕ} {d : Data} {u : ℂ}

theorem eventually_below (hu : u.im < 0) : ∀ᶠ v : ℂ in 𝓝 u, v.im < 0 :=
  (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hu

theorem scalar_row_deriv {f : ℂ → ℂ} {f' : ℂ} (hd : HasDerivAt f f' u)
    (x τ : ℂ) (hne : τ - u ≠ 0) :
    HasDerivAt (fun v ↦ x - f v / (kappa * (τ-v)))
      (f u / (8 * Real.pi * Complex.I * ((τ-u)/(2*Complex.I))^2) - f' / (kappa * (τ-u))) u := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk : kappa ≠ 0 := by unfold kappa; exact mul_ne_zero (mul_ne_zero two_ne_zero hp) Complex.I_ne_zero
  have he := (hd.fun_div (((hasDerivAt_id' u).const_sub τ).const_mul kappa)
    (mul_ne_zero hk hne)).const_sub x
  convert he using 1
  rw [kappa, div_pow, mul_pow, Complex.I_sq]
  field_simp
  ring

theorem jac_pair_deriv (h ξ : Walls d) (hu : u.im < 0) (x : ThetaVector d.n j) :
    HasDerivAt (fun v ↦ pair (jac h v ξ) x)
      (pair (linearized (completion h u) u (jac h u ξ)) x) u := by
  unfold pair
  exact HasDerivAt.fun_sum fun i _ ↦ (jac_deriv h ξ hu (m := i.1.val) i.2).mul_const (x.2 i)

namespace WallFamily
variable (F : WallFamily n r) {p : Parameters r}

theorem inverse_pair_deriv (hp : p ∈ F.domain) (hu : u.im < 0) (x : ThetaVector n j)
    (ξ : Walls (F.data p hp)) :
    HasDerivAt (fun v ↦ pair ξ ((F.change j p v).symm x))
      (pair ξ ((F.change j p u).symm (F.connection j p u x))) u := by
  rw [F.inverse_pair hp hu, F.connection_pair hp]
  apply (jac_pair_deriv (F.walls p) ξ hu x).congr_of_eventuallyEq
  filter_upwards [eventually_below hu] with v hv
  exact F.inverse_pair hp hv x ξ

theorem inverse_scalar_deriv (hp : p ∈ F.domain) (hu : u.im < 0) (x : ThetaVector n j) :
    HasDerivAt (fun v ↦ ((F.change j p v).symm x).1)
      ((F.change j p u).symm (F.connection j p u x)).1 u := by
  let ξ := Walls.weight (d := F.data p hp) (F.walls p)
  have he (v : ℂ) (hv : v.im < 0) (y : ThetaVector n j) :
      pair ξ ((F.change j p v).symm y) =
        pair (d := F.data p hp) (Walls.weight (completion (F.walls p) v)) y := by
    rw [F.inverse_pair hp hv]
    exact congrArg (fun w : Walls (F.data p hp) ↦ pair w y)
      (completion_variation_weight _ _ _ (fun η ↦ jac_spec _ η _))
  have hne : p.1-u ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := F.upper p hp
    rw [h] at this
    exact (hu.trans this).false
  have hd := scalar_row_deriv (F.inverse_pair_deriv hp hu x ξ) x.1 p.1 hne
  rw [he u hu x, he u hu (F.connection j p u x)] at hd
  rw [F.inverse_scalar hp hu, F.connection_scalar hp]
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_below hu] with v hv
  simp only [F.inverse_scalar hp hv, he v hv]

theorem inverse_deriv (hp : p ∈ F.domain) (hu : u.im < 0) (x : ThetaVector n j) :
    HasDerivAt (fun v ↦ (F.change j p v).symm x)
      ((F.change j p u).symm (F.connection j p u x)) u := by
  refine (F.inverse_scalar_deriv hp hu x).prodMk (hasDerivAt_pi.mpr fun i ↦ ?_)
  have he (y : ThetaVector n j) := pair_unitWall (d := F.data p hp) i y
  simpa only [he] using! F.inverse_pair_deriv hp hu x (unitWall i)

end WallFamily
end FormalNeighborhoods
