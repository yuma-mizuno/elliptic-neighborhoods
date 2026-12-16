module

public import FormalNeighborhoods.Harmonic.Projection.Wall.Residue

/-! The wall Hamiltonian variation paired with a meromorphic standard expansion. -/
@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Series Finset

variable {d : Data}
/-- The ordered product of ray flows acting on a series, with the first slope acting on the outside.
-/
def wallProduct {d : Data} (h : Walls d) (ss : List ℚ) (F : Series) : Series :=
  ss.foldr (rayFlow h) F

theorem entire_wallProduct {d : Data} (h : Walls d) (ss : List ℚ) {F : Series}
    (hF : Entire F) : Entire (wallProduct h ss F) := by
  induction ss with
  | nil => exact hF
  | cons s ss ih =>
    change Entire (rayFlow h s (wallProduct h ss F))
    rw [rayFlow_eq_flow]
    exact entire_flow (entire_wall h s) ih (wall_positive h s)


/-- The right logarithmic derivative of the finite ordered wall product, written
as a sum of the inserted variations conjugated by the preceding factors. -/
def hamVariation {d : Data} (h ξ : Walls d) (ss : List ℚ) : Series :=
  ∑ s ∈ ss.toFinset, wallProduct h (ss.filter fun t ↦ decide (t < s)) (wall ξ s)
theorem hamVariation_entire (h ξ : Walls d) (ss : List ℚ) : Entire (hamVariation h ξ ss) := by
  intro j z
  rw [hamVariation, map_sum]
  have h := Finset.analyticAt_sum ss.toFinset (fun s _ ↦
    entire_wallProduct h (ss.filter fun t ↦ decide (t < s)) (entire_wall ξ s) j z)
  exact h

theorem hamVariation_positive (h ξ : Walls d) (ss : List ℚ) : JetEq 1 (hamVariation h ξ ss) 0 := by
  have hp (s : ℚ) (tt : List ℚ) : JetEq 1 (wallProduct h tt (wall ξ s)) 0 := by
    induction tt with
    | nil => exact wall_positive ξ s
    | cons t tt ih =>
      change JetEq 1 (rayFlow h t (wallProduct h tt (wall ξ s))) 0
      rw [rayFlow_eq_flow]
      exact flow_preserves_order (wall_positive h t) ih
  intro j hj
  rw [hamVariation, map_sum, map_zero]
  exact sum_eq_zero fun s _ ↦ hp s _ j hj

theorem hamVariation_periodic (h ξ : Walls d) (ss : List ℚ) : PeriodicSeries (hamVariation h ξ ss) := by
  have hp (s : ℚ) (tt : List ℚ) : deckPull d (1,0) (wallProduct h tt (wall ξ s)) =
      wallProduct h tt (wall ξ s) := by
    induction tt with
    | nil => exact deckPull_int_wall 1 ξ s
    | cons t tt ih =>
      change deckPull d (1,0) (rayFlow h t (wallProduct h tt (wall ξ s))) = _
      rw [deckPull_int_rayFlow, ih]
      rfl
  intro j z
  simp only [hamVariation, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun s _ ↦ ?_
  simpa only [coeff_deckPull_int, Int.cast_one] using congrFun (congrArg (coeff j) (hp s _)) z

end FormalNeighborhoods
