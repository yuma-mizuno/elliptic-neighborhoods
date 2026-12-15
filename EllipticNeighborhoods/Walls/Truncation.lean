module

public import EllipticNeighborhoods.Formal.Raising
public import EllipticNeighborhoods.Walls.NormalForm
public import EllipticNeighborhoods.Walls.Slopes

/-! Stability of ordered wall products under changing the height bound. -/
public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries

private def wallsAction {d : Data} (h : Walls d) (ss : List ℚ) (F : Series) : Series :=
  ss.foldr (wallFlow h) F

private theorem standardStep_eq_wallsAction {d : Data} (h : Walls d) (ss : List ℚ) (F : Series) :
    standardStep h ss F = wallsAction h ss (deckPull d (0, 1) F) := by
  unfold standardStep wallsAction
  congr 1
  ext m z
  simp [deckPull, Data.shift]

private theorem flow_congr_hamiltonian {F H K : Series} {m : ℕ} (h : EqBelow m H K) :
    EqBelow m (flow H F) (flow K F) := by
  have hi (i : ℕ) : EqBelow m ((bracket H)^[i] F) ((bracket K)^[i] F) := by
    induction i with
    | zero => exact EqBelow.refl _
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact h.bracket ih
  intro j hj
  funext z
  simp only [flow, coeff_mk]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hi i j hj]

private theorem wall_congr_list {d : Data} {h h' : Walls d} {m : ℕ}
    (hh' : ∀ j < m, h j = h' j) (s : ℚ) : EqBelow m (wall h s) (wall h' s) := by
  intro j hj
  funext z
  simp only [wall, coeff_mk]
  split_ifs
  · unfold Walls.entry
    rw [hh' j hj]
  · rfl

private theorem wallFlow_congr_list {d : Data} {h h' : Walls d} {m : ℕ}
    (hh' : ∀ j < m, h j = h' j) (s : ℚ) (F G : Series) (hFG : EqBelow m F G) :
    EqBelow m (wallFlow h s F) (wallFlow h' s G) := by
  have h₁ : EqBelow m (flow (wall h s) F) (flow (wall h' s) F) :=
    flow_congr_hamiltonian (F := F) (wall_congr_list hh' s)
  have h₂ : EqBelow m (flow (wall h' s) F) (flow (wall h' s) G) := hFG.flow (H := wall h' s)
  rw [wallFlow_eq_flow, wallFlow_eq_flow]
  exact h₁.trans h₂

@[expose] def activeSlope (m : ℕ) (s : ℚ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < m ∧ ∃ p : ℤ, s * k = (p : ℚ)

theorem wall_inactive_order {d : Data} (h : Walls d) {m : ℕ} {s : ℚ}
    (hs : ¬ activeSlope m s) : EqBelow m (wall h s) 0 := by
  intro j hj
  funext z
  simp only [wall, coeff_mk, map_zero]
  split_ifs with h
  · exact (hs ⟨j, h.1, hj, _, h.2.symm⟩).elim
  · rfl

private theorem wallsAction_filter_active {d : Data} (h : Walls d) (m : ℕ)
    [DecidablePred (activeSlope m)] (ss : List ℚ) (F : Series) :
    EqBelow m (wallsAction h ss F) (wallsAction h (ss.filter fun s ↦ decide (activeSlope m s)) F) := by
  induction ss with
  | nil => exact EqBelow.refl _
  | cons s ss ih =>
    by_cases hs : activeSlope m s
    · simpa only [wallsAction, List.foldr_cons, List.filter_cons, decide_eq_true hs,
        ite_eq_left, wallFlow_eq_flow] using ih.flow (H := wall h s)
    · have hskip : EqBelow m (flow (wall h s) (wallsAction h ss F)) (wallsAction h ss F) := by
        by_cases hm : m = 0
        · subst m
          exact eqBelow_zero _ _
        · simpa only [add_zero] using flow_identity_below (Nat.pos_of_ne_zero hm)
            (wall_inactive_order h hs) (eqBelow_zero _ _)
      simp only [wallsAction, List.foldr_cons, List.filter_cons, decide_eq_false hs,
        wallFlow_eq_flow]
      exact hskip.trans ih

private theorem foldr_rel {ι A : Type*} (r : A → A → Prop) (f g : ι → A → A)
    (h : ∀ i x y, r x y → r (f i x) (g i y)) (ss : List ι) {x y : A} (hxy : r x y) :
    r (ss.foldr f x) (ss.foldr g y) := by
  induction ss with
  | nil => exact hxy
  | cons s ss ih => exact h _ _ _ ih

private theorem wallsAction_congr_walls {d : Data} {h h' : Walls d} {m : ℕ}
    (hh' : ∀ j < m, h j = h' j) (ss : List ℚ) (F : Series) :
    EqBelow m (wallsAction h ss F) (wallsAction h' ss F) :=
  foldr_rel (EqBelow m) (wallFlow h) (wallFlow h') (wallFlow_congr_list hh') ss (EqBelow.refl F)

theorem foldr_wallFlow_eqBelow_of_active_mem {d : Data} (h : Walls d) {m : ℕ} {ss ss' : List ℚ}
    (hs : ss.Pairwise (· < ·)) (hs' : ss'.Pairwise (· < ·))
    (hmem : ∀ s : ℚ, activeSlope m s → (s ∈ ss ↔ s ∈ ss')) (F : Series) :
    EqBelow m (ss.foldr (wallFlow h) F) (ss'.foldr (wallFlow h) F) := by
  classical
  let active (s : ℚ) := decide (activeSlope m s)
  have hl : ss.filter active = ss'.filter active := by
    apply (hs.filter active).eq_of_mem_iff (hs'.filter active)
    intro s
    simp only [List.mem_filter, active, decide_eq_true_eq]
    exact and_congr_left (hmem s)
  have h₁ := wallsAction_filter_active h m ss F
  have h₂ := wallsAction_filter_active h m ss' F
  change EqBelow m (wallsAction h ss F) (wallsAction h (ss.filter active) F) at h₁
  rw [hl] at h₁
  exact h₁.trans h₂.symm

theorem EqBelow.standardStep {d : Data} {m : ℕ} {F G : Series} (h : EqBelow m F G)
    (hh : Walls d) (ss : List ℚ) : EqBelow m (EllipticNeighborhoods.standardStep hh ss F)
      (EllipticNeighborhoods.standardStep hh ss G) := by
  rw [standardStep_eq_wallsAction, standardStep_eq_wallsAction]
  unfold wallsAction
  exact foldr_rel (EqBelow m) (wallFlow hh) (wallFlow hh)
    (wallFlow_congr_list (fun _ _ ↦ rfl)) ss (h.deckPull d (0, 1))

/-- Every chosen height bound at least `m-1` computes the same coefficients below
`m` from the same lower wall data. This also applies to the additive base coordinate. -/
theorem standardStep_eqBelow_of_wall_eq {d : Data} {μ : ℝ} {M M' m : ℕ}
    {ss ss' : List ℚ} (hss : IsSlopeList d μ M ss) (hss' : IsSlopeList d μ M' ss')
    (hM : m ≤ M + 1) (hM' : m ≤ M' + 1) {h h' : Walls d}
    (hh' : ∀ j < m, h j = h' j) (F : Series) :
    EqBelow m (standardStep h ss F) (standardStep h' ss' F) := by
  classical
  let active (s : ℚ) := decide (activeSlope m s)
  have hlist : ss.filter active = ss'.filter active := by
    apply (hss.1.filter active).eq_of_mem_iff (hss'.1.filter active)
    intro s
    have hmem {N : ℕ} {xs : List ℚ} (hx : IsSlopeList d μ N xs) (hN : m ≤ N + 1) :
        s ∈ xs.filter active ↔ μ < (s : ℝ) ∧ (s : ℝ) ≤ μ + d.n ∧ activeSlope m s := by
      rw [List.mem_filter]
      simp only [active, decide_eq_true_eq]
      constructor
      · rintro ⟨hs, ha⟩
        exact ⟨(hx.2 s).mp hs |>.1, (hx.2 s).mp hs |>.2.1, ha⟩
      · rintro ⟨hμ, hμ', ⟨k, hk, hkm, p, hp⟩⟩
        exact ⟨(hx.2 s).mpr ⟨hμ, hμ', k, hk, by omega, p, hp⟩, ⟨k, hk, hkm, p, hp⟩⟩
    exact (hmem hss hM).trans (hmem hss' hM').symm
  rw [standardStep_eq_wallsAction, standardStep_eq_wallsAction]
  have h₁ := wallsAction_filter_active h m ss (deckPull d (0, 1) F)
  have h₂ := wallsAction_filter_active h' m ss' (deckPull d (0, 1) F)
  rw [show (ss.filter fun s ↦ decide (activeSlope m s)) =
    (ss'.filter fun s ↦ decide (activeSlope m s)) from hlist] at h₁
  exact h₁.trans ((wallsAction_congr_walls hh' _ _).trans h₂.symm)

end EllipticNeighborhoods
