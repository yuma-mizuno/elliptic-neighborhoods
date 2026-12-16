module

public import FormalNeighborhoods.Completion.Interpolation
public import FormalNeighborhoods.Completion.Change

/-! Differentiating the anomaly in the initial conditions. Interpolation reduces
the exchange of the two derivatives to a finite sum. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Completion
open Filter
open scoped Topology
variable {d : Data} {u : ℂ} {m : ℕ}

theorem variation_sum {ι : Type} (s : Finset ι) {U : ι → Walls d → ℂ}
    (hu : ∀ i, HasVariation (U i)) : HasVariation (d := d) (fun x ↦ ∑ i ∈ s, U i x) := by
  intro h
  choose L e using fun i ↦ hu i h
  refine ⟨∑ i ∈ s, L i, fun γ ξ he hd ↦ ?_⟩
  rw [LinearMap.sum_apply]
  exact HasDerivAt.fun_sum fun i _ ↦ e i γ ξ he hd

theorem anomaly_variation (d : Data) (u : ℂ) (k : Fin (d.n*m)) :
    HasVariation (d := d) (fun c ↦ anomaly d u c m k) := by
  unfold anomaly
  by_cases hu : u.im < 0
  · simp only [dite_eq_left hu]
    exact (HasVariation.const _).mul (variation_sum _ fun a ↦
      (HasVariation.const _).mul (variation_sum _ fun i ↦ variation_sum _ fun j ↦
        ((HasVariation.const _).mul (HasVariation.coord _ i)).mul (HasVariation.coord _ j)))
  · simp only [dite_eq_right hu]
    exact HasVariation.const 0

/-- The derivative of the anomaly at the stated wall row, as a complex-linear map on wall
directions. -/
def linearized (c : Walls d) (u : ℂ) : Walls d →ₗ[ℂ] Walls d :=
  LinearMap.pi fun _ ↦ LinearMap.pi fun k ↦ ((anomaly_variation d u k).line c).choose

theorem linearized_spec (c ξ : Walls d) (u : ℂ) (m : ℕ) (k : Fin (d.n*m)) :
    HasDerivAt (fun z : ℂ ↦ anomaly d u (c + z • ξ) m k) (linearized c u ξ m k) 0 :=
  ((anomaly_variation d u k).line c).choose_spec ξ

theorem linearized_congr (c : Walls d) (u : ℂ) {ξ η : Walls d} (he : ∀ a < m, ξ a = η a) :
    linearized c u ξ m = linearized c u η m := by
  funext k
  rw [← (linearized_spec c ξ u m k).deriv, ← (linearized_spec c η u m k).deriv]
  exact congrArg (fun f : ℂ → ℂ ↦ deriv f 0) (funext fun z ↦
    anomaly_congr_below _ _ (fun a ha ↦ by simp [he a ha]))

/-- The derivative of completion at the stated walls and lower parameter, as a complex-linear map on
wall directions. -/
def jac (h : Walls d) (u : ℂ) : Walls d →ₗ[ℂ] Walls d :=
  LinearMap.pi fun m ↦ LinearMap.pi fun k ↦
    (((separated_completion m k).variation u).line h).choose

theorem jac_spec (h ξ : Walls d) (u : ℂ) (m : ℕ) (k : Fin (d.n*m)) :
    HasDerivAt (fun z : ℂ ↦ completion (h + z • ξ) u m k) (jac h u ξ m k) 0 :=
  (((separated_completion m k).variation u).line h).choose_spec ξ

/-- In the first row in which the initial walls vary, the derivative of completion is the identity.
-/
theorem jac_top (h ξ : Walls d) (hu : u.im < 0) (he : ∀ a < m, ξ a = 0) :
    jac h u ξ m = ξ m := by
  obtain ⟨J,hd,hJ⟩ := completion_variation h u hu
  funext k
  exact ((jac_spec h ξ u m k).unique (hd ξ m k)).trans (congrFun (hJ ξ m he) k)

theorem jac_samples (h ξ : Walls d) (hu : u.im < 0) (k : Fin (d.n*m)) :
    jac h u ξ m k = ∑ i ∈ Finset.range (m+1),
      completion (h + node i • ξ) u m k * slope m i :=
  (jac_spec h ξ u m k).unique (completion_line h ξ hu k).derivative

theorem initial_samples (h ξ : Walls d) (k : Fin (d.n*m)) :
    ξ m k = ∑ i ∈ Finset.range (m+1), (h + node i • ξ) m k * slope m i := by
  have H := ((hasDerivAt_id' (0 : ℂ)).mul_const (ξ m k)).const_add (h m k)
  rw [one_mul] at H
  exact H.unique (line_initial h ξ k).derivative

theorem jac_deriv (h ξ : Walls d) (hu : u.im < 0) (k : Fin (d.n*m)) :
    HasDerivAt (fun v ↦ jac h v ξ m k) (linearized (completion h u) u (jac h u ξ) m k) u := by
  let G (t : ℂ) := completion (h + t • ξ) u
  have hd := (anomaly_variation d u k).curve
    (linearized_spec (completion h u) (jac h u ξ) u m k) G (by simp [G]) (jac_spec h ξ u)
  have he := hd.unique (anomaly_line G u (fun _ _ i ↦ completion_line h ξ hu i) k).derivative
  rw [he]
  have H : HasDerivAt (fun v ↦ ∑ i ∈ Finset.range (m+1),
      completion (h + node i • ξ) v m k * slope m i)
      (∑ i ∈ Finset.range (m+1), anomaly d u (G (node i)) m k * slope m i) u :=
    HasDerivAt.fun_sum fun i _ ↦ ((completion_spec _).equation m k u hu).mul_const _
  refine H.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_lt Complex.continuous_im continuous_const |>.mem_nhds hu] with v hv
  exact jac_samples h ξ hv k

end FormalNeighborhoods.Completion
