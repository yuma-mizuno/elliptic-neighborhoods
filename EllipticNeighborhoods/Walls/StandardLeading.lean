module

public import EllipticNeighborhoods.Walls.PeriodicDifference

/-! The leading change of an ordered wall product when one degree is modified. -/
public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries

theorem order_degreeWall {d : Data} {m : ℕ} (u : Fin (d.n * m) → ℂ) (s : ℚ) :
    EqBelow m (wall (degreeWalls d m u) s) 0 := by
  intro j hj
  funext z
  simp only [wall, coeff_mk, map_zero]
  split_ifs
  · unfold Walls.entry
    split_ifs
    · simp [degreeWalls, hj.ne]
    · rw [zero_mul]; rfl
  · rfl

private def wallsAction {d : Data} (h : Walls d) (ss : List ℚ) (F : Series) : Series :=
  ss.foldr (wallFlow h) F

private theorem wallsAction_entire {d : Data} (h : Walls d) (ss : List ℚ) {F : Series}
    (hF : Entire F) : Entire (wallsAction h ss F) := by
  induction ss with
  | nil => exact hF
  | cons s ss ih =>
    change Entire (wallFlow h s (wallsAction h ss F))
    rw [wallFlow_eq_flow]
    exact entire_flow (entire_wall h s) ih (wall_positive h s)

private theorem wallsAction_first {d : Data} (h : Walls d) (ss : List ℚ) {F : Series} {k : ℕ}
    (hF : EqBelow k F 0) : EqBelow (k + 1) (wallsAction h ss F) F := by
  induction ss with
  | nil => exact EqBelow.refl _
  | cons s ss ih =>
    have hF' : EqBelow k (wallsAction h ss F) 0 := (ih.mono (by omega)).trans hF
    change EqBelow (k + 1) (wallFlow h s (wallsAction h ss F)) F
    rw [wallFlow_eq_flow]
    have hstep : EqBelow (k + 1) (flow (wall h s) (wallsAction h ss F)) (wallsAction h ss F) :=
      by simpa only [Nat.add_comm] using flow_identity_below Nat.zero_lt_one (wall_positive h s) hF'
    exact hstep.trans ih

private theorem wallFlow_degree_add {d : Data} (h : Walls d) {m k : ℕ}
    (hm : 0 < m) (u : Fin (d.n * m) → ℂ) (s : ℚ) {F : Series}
    (hF : Entire F) (hF₀ : EqBelow k F 0) :
    EqBelow (m + k + 1) (wallFlow (h + degreeWalls d m u) s F)
      (wallFlow h s F + bracket (wall (degreeWalls d m u) s) F) := by
  let U := wall (degreeWalls d m u) s
  let H := wall h s
  have hU₀ : EqBelow m U 0 := order_degreeWall u s
  have hU : Entire U := entire_wall _ _
  have hH : Entire H := entire_wall _ _
  have hH₀ : EqBelow 1 H 0 := wall_positive _ _
  have ht := (flow_leading hm hU₀ hF₀).flow (H := H)
  have hB := entire_bracket hU hF
  have hB₀ := bracket_order hU₀ hF₀
  rw [flow_add hH hF hB hH₀] at ht
  have hs : EqBelow (m + k + 1) (flow H (bracket U F)) (bracket U F) := by
    simpa only [Nat.add_comm] using flow_identity_below Nat.zero_lt_one hH₀ hB₀
  rw [wallFlow_add h (degreeWalls d m u) s hF, wallFlow_eq_flow, wallFlow_eq_flow, wallFlow_eq_flow]
  exact ht.trans ((EqBelow.refl _).add hs)

private theorem entire_sum_brackets {d : Data} {m : ℕ} (u : Fin (d.n * m) → ℂ)
    {F : Series} (hF : Entire F) (ss : List ℚ) :
    Entire ((ss.map fun s ↦ bracket (wall (degreeWalls d m u) s) F).sum) := by
  induction ss with
  | nil => exact Entire.zero
  | cons s _ ih => exact (entire_bracket (entire_wall _ s) hF).add ih

private theorem order_sum_brackets {d : Data} {m k : ℕ} (u : Fin (d.n * m) → ℂ)
    {F : Series} (hF : EqBelow k F 0) (ss : List ℚ) :
    EqBelow (m + k) ((ss.map fun s ↦ bracket (wall (degreeWalls d m u) s) F).sum) 0 := by
  induction ss with
  | nil => exact EqBelow.refl _
  | cons s ss ih =>
    change EqBelow (m + k) (bracket (wall (degreeWalls d m u) s) F +
      (ss.map fun s ↦ bracket (wall (degreeWalls d m u) s) F).sum) 0
    simpa only [add_zero] using (bracket_order (order_degreeWall u s) hF).add ih

private theorem wallsAction_degree_add {d : Data} (h : Walls d) {m k : ℕ}
    (hm : 0 < m) (u : Fin (d.n * m) → ℂ) (ss : List ℚ) {F : Series}
    (hF : Entire F) (hF₀ : EqBelow k F 0) :
    EqBelow (m + k + 1) (wallsAction (h + degreeWalls d m u) ss F)
      (wallsAction h ss F + (ss.map fun s ↦ bracket (wall (degreeWalls d m u) s) F).sum) := by
  induction ss with
  | nil =>
    change EqBelow (m + k + 1) F (F + 0)
    rw [add_zero]
    exact EqBelow.refl _
  | cons s ss ih =>
    let A := wallsAction (h + degreeWalls d m u) ss F
    let C₀ := wallsAction h ss F
    let S := (ss.map fun t ↦ bracket (wall (degreeWalls d m u) t) F).sum
    let U := wall (degreeWalls d m u) s
    let H := wall h s
    have hH₀ : EqBelow 1 H 0 := wall_positive _ _
    have hA : Entire A := wallsAction_entire _ _ hF
    have hC₀ : Entire C₀ := wallsAction_entire _ _ hF
    have hAFirst : EqBelow (k + 1) A F := wallsAction_first _ _ hF₀
    have hA₀ : EqBelow k A 0 := (hAFirst.mono (by omega)).trans hF₀
    have hS : Entire S := entire_sum_brackets u hF ss
    have hS₀ : EqBelow (m + k) S 0 := order_sum_brackets u hF₀ ss
    have h₁ := wallFlow_degree_add h hm u s hA hA₀
    have h₂ : EqBelow (m + k + 1) (flow H A) (flow H (C₀ + S)) := ih.flow
    rw [flow_add (entire_wall h s) hC₀ hS hH₀] at h₂
    have h₃ : EqBelow (m + k + 1) (flow H S) S := by
      simpa only [Nat.add_comm] using flow_identity_below Nat.zero_lt_one hH₀ hS₀
    have h₄ : EqBelow (m + k + 1) (bracket U A) (bracket U F) := by
      simpa only [Nat.add_assoc] using bracket_right_raises_congruence (entire_wall _ s)
        hA hF (order_degreeWall u s) hAFirst
    simp only [wallFlow_eq_flow] at h₁
    change EqBelow (m + k + 1) _ (wallFlow h s C₀ + (bracket U F + S))
    rw [wallFlow_eq_flow]
    rw [add_comm (bracket U F) S, ← add_assoc]
    exact h₁.trans ((h₂.trans ((EqBelow.refl _).add h₃)).add h₄)

private theorem standardStep_eq_wallsAction {d : Data} (h : Walls d) (ss : List ℚ) (F : Series) :
    standardStep h ss F = wallsAction h ss (deckPull d (0, 1) F) := by
  unfold standardStep wallsAction
  congr 1
  ext m z
  simp [deckPull, Data.shift]

/-- Changing the height-`m` wall coefficients changes the ordered wall product
by their sum in the first affected relative degree, after the bare deck step. -/
theorem standardStep_degree_add {d : Data} (h : Walls d) {m k : ℕ}
    (hm : 0 < m) (u : Fin (d.n * m) → ℂ) (ss : List ℚ) {F : Series}
    (hF : Entire F) (hF₀ : EqBelow k F 0) :
    EqBelow (m + k + 1) (standardStep (h + degreeWalls d m u) ss F)
      (standardStep h ss F +
        (ss.map fun s ↦ bracket (wall (degreeWalls d m u) s) (deckPull d (0, 1) F)).sum) := by
  rw [standardStep_eq_wallsAction, standardStep_eq_wallsAction]
  have hF₁ : EqBelow k (deckPull d (0, 1) F) 0 := by
    simpa only [deckPull_zero] using hF₀.deckPull d (0, 1)
  exact wallsAction_degree_add h hm u ss (entire_deckStep d hF) hF₁

theorem standardStep_degree_add_below {d : Data} (h : Walls d) {m k : ℕ}
    (hm : 0 < m) (u : Fin (d.n * m) → ℂ) (ss : List ℚ) {F : Series}
    (hF : Entire F) (hF₀ : EqBelow k F 0) :
    EqBelow (m + k) (standardStep (h + degreeWalls d m u) ss F) (standardStep h ss F) := by
  have ho : EqBelow k (deckPull d (0, 1) F) 0 :=
    by simpa only [deckPull_zero] using hF₀.deckPull d (0, 1)
  have ht := (EqBelow.refl (standardStep h ss F)).add (order_sum_brackets u ho ss)
  exact ((standardStep_degree_add h hm u ss hF hF₀).mono (by omega)).trans
    (by simpa only [add_zero] using ht)

theorem deckStep_base (d : Data) : deckPull d (0, 1) Series.base = C (fun z ↦ z + d.τ) := by
  ext j z
  cases j <;> simp [deckPull, Series.base, Data.shift, coeff_C]

private theorem dz_deckStep_base (d : Data) : dz (deckPull d (0, 1) Series.base) = 1 := by
  ext j z
  rw [deckStep_base, coeff_dz, coeff_C, coeff_one]
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_ne_zero, ite_false]
    exact deriv_const z 0

private theorem euler_deckStep_base (d : Data) : euler (deckPull d (0, 1) Series.base) = 0 := by
  ext j z
  rw [deckStep_base, coeff_euler, coeff_C, map_zero]
  cases j <;> simp

theorem bracket_deckStep_base (d : Data) (H : Series) :
    bracket H (deckPull d (0, 1) Series.base) = C (fun _ ↦ kappa⁻¹) * euler H := by
  rw [bracket, dz_deckStep_base, euler_deckStep_base, mul_one, mul_zero, sub_zero]

/-- In degree `m`, the change of height-`m` walls on the base coordinate is the same
sum as in the periodic difference equation. -/
theorem standardStep_degree_add_base {d : Data} (h : Walls d) {m : ℕ}
    (hm : 0 < m) (u : Fin (d.n * m) → ℂ) {ss : List ℚ} (hss : ss.Nodup) (z : ℂ) :
    coeff m (standardStep (h + degreeWalls d m u) ss Series.base) z =
      coeff m (standardStep h ss Series.base) z +
        ∑ s ∈ ss.toFinset, kappa⁻¹ * m * coeff m (wall (degreeWalls d m u) s) z := by
  have hbase : Entire Series.base := by
    intro j z
    rw [Series.base, coeff_C]
    split_ifs
    · exact analyticAt_id
    · exact analyticAt_const
  have hc := (standardStep_degree_add h hm u ss hbase (eqBelow_zero _ _)) m (by omega)
  rw [← List.sum_toFinset _ hss, map_add, map_sum] at hc
  have hz := congrFun hc z
  simp only [Pi.add_apply, Finset.sum_apply, bracket_deckStep_base, coeff_C_mul, coeff_euler,
    Pi.mul_apply, Pi.natCast_apply] at hz
  simpa only [mul_assoc] using hz

end EllipticNeighborhoods
