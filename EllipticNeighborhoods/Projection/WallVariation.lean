module

public import EllipticNeighborhoods.Projection.WallChange

/-! The wall Hamiltonian variation paired with a meromorphic standard expansion. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series Finset

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {h : Walls d} {μ : ℝ} {m : ℕ}

private theorem transverseCT_prefix_term (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h)
    (ξ : Walls d) (a : Am g.S m) {ss : List ℚ} (hs : IsSlopeList d μ m ss)
    {s : ℚ} (hmem : s ∈ ss) :
    transverseCT m (wallProduct h (ss.filter fun t ↦ decide (t < s)) (wall ξ s) *
      onLog (standardSeries hΩ hh m μ a)) =
    transverseCT m (wall ξ s * onLog (standardSeries hΩ hh m s a)) := by
  let pre := ss.filter fun t ↦ decide (t < s)
  let crossing := pre ++ [s]
  let F := onLog (standardSeries hΩ hh m μ a)
  let G := onLog (standardSeries hΩ hh m s a)
  have heF : Entire F := entire_onLog (standardSeries_spec hΩ hh μ a).1
  have heG : Entire G := entire_onLog (standardSeries_spec hΩ hh s a).1
  have hl := (hs.2 s).mp hmem
  have hcross : ∀ t : ℚ, t ∈ crossing ↔ μ < (t : ℝ) ∧ (t : ℝ) ≤ s ∧ hitsDegree m t := by
    intro t
    change (t ∈ pre ++ [s]) ↔ _
    rw [List.mem_append, List.mem_singleton, List.mem_filter]
    constructor
    · rintro (⟨ht, ht'⟩ | rfl)
      · have ht' : t < s := of_decide_eq_true ht'
        exact ⟨((hs.2 t).mp ht).1, (Rat.cast_lt.mpr ht').le, ((hs.2 t).mp ht).2.2⟩
      · exact ⟨hl.1, le_rfl, hl.2.2⟩
    · intro ht
      rcases lt_or_eq_of_le ht.2.1 with hlt | he
      · have hlt : t < s := Rat.cast_lt.mp hlt
        exact Or.inl ⟨(hs.2 t).mpr ⟨ht.1, ht.2.1.trans hl.2.1, ht.2.2⟩, decide_eq_true hlt⟩
      · exact Or.inr (Rat.cast_injective he)
  have hsort : crossing.Pairwise (· < ·) := by
    apply List.pairwise_append.mpr
    refine ⟨hs.1.filter _, by simp, ?_⟩
    intro t ht u hu
    obtain rfl := List.mem_singleton.mp hu
    exact of_decide_eq_true (List.mem_filter.mp ht).2
  have hchange : EqBelow (m+1) F (poleProduct h crossing m G) :=
    (standardSeries_spec hΩ hh μ a).move_cut hΩ hl.1.le
      (standardSeries_spec hΩ hh s a) hsort hcross
  have he := (EqBelow.refl (wallProduct h pre (wall ξ s))).mul hchange
  change transverseCT m (wallProduct h pre (wall ξ s) * F) =
    transverseCT m (wall ξ s * G)
  rw [transverseCT_eq_of_eqBelow he]
  have hp : poleProduct h crossing m G = poleProduct h pre m (poleFlow m (wall h s) G) := by
    rw [show crossing = pre ++ [s] from rfl, poleProduct, List.foldr_append]
    rfl
  rw [hp]
  rw [← poleProduct_mul h pre m (entire_wall ξ s) (entire_poleFlow m (entire_wall h s) heG),
    transverseCT_poleProduct h pre m ((entire_wall ξ s).mul (entire_poleFlow m (entire_wall h s) heG))
      ((PeriodicSeries.wall ξ s).mul d ((PeriodicSeries.wall h s).poleFlow d m (PeriodicSeries.onLog _)))]
  rw [← wallFlow_sameSlope h ξ s, wallFlow_eq_flow,
    ← poleFlow_mul m (entire_wall h s) (entire_wall ξ s) heG (wall_positive h s),
    transverseCT_poleFlow d m (entire_wall h s) ((entire_wall ξ s).mul heG)
      (PeriodicSeries.wall h s) ((PeriodicSeries.wall ξ s).mul d (PeriodicSeries.onLog _))]
  rw [← wallFlow_eq_flow, wallFlow_sameSlope]

/-- The right logarithmic derivative of the finite ordered wall product, written
as a sum of the inserted variations conjugated by the preceding factors. -/
def wallVariation {d : Data} (h ξ : Walls d) (ss : List ℚ) : Series :=
  ∑ s ∈ ss.toFinset, wallProduct h (ss.filter fun t ↦ decide (t < s)) (wall ξ s)

/-- At each crossed wall the conjugated variation can be paired using the standard
expansion taken precisely at that wall's slope. -/
theorem wall_variation_centers (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h)
    (ξ : Walls d) (a : Am g.S m) {ss : List ℚ} (hs : IsSlopeList d μ m ss) :
    transverseCT m (wallVariation h ξ ss * onLog (standardSeries hΩ hh m μ a)) =
      ∑ s ∈ ss.toFinset, transverseCT m (wall ξ s * onLog (standardSeries hΩ hh m s a)) := by
  rw [wallVariation, sum_mul, transverseCT_sum _ (fun s _ ↦
    (entire_wallProduct h _ (entire_wall ξ s)).mul (entire_onLog (standardSeries_spec hΩ hh μ a).1))]
  exact sum_congr rfl fun s hs' ↦ transverseCT_prefix_term hΩ hh ξ a hs (List.mem_toFinset.mp hs')

private theorem wallHeight_repr {ss : List ℚ} (hs : IsSlopeList d μ m ss)
    (hμ₀ : μ < 0) (hμ₁ : -(1 : ℝ) / (m+1) < μ) {k : ℕ} (hk : k ≤ m)
    {s : ℚ} (hmem : s ∈ ss) (hact : 0 < k ∧ (⌊s*k⌋ : ℚ) = s*k) :
    ∃ j : Fin (d.n*k), (j.val : ℤ) = ⌊s*k⌋ ∧ (j.val : ℝ) / k = (s : ℝ) := by
  let p : ℤ := ⌊s*k⌋
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hact.1
  have hmpos : 0 < (m : ℝ) + 1 := by positivity
  have hk' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
  have hlo : -(1 : ℝ) < μ * k := by
    have hh := mul_lt_mul_of_pos_right hμ₁ hkpos
    have he : (-(1 : ℝ) / ((m : ℝ)+1)) * k > -1 := by
      rw [div_mul_eq_mul_div]
      apply (lt_div_iff₀ hmpos).mpr
      nlinarith
    exact he.trans hh
  have he : (p : ℝ) = (s : ℝ) * k := by
    exact_mod_cast hact.2
  have hlow : -(1 : ℝ) < (p : ℝ) := by
    rw [he]
    exact hlo.trans (mul_lt_mul_of_pos_right ((hs.2 s).mp hmem).1 hkpos)
  have hupper : (p : ℝ) < (d.n : ℝ) * k := by
    rw [he]
    exact mul_lt_mul_of_pos_right (((hs.2 s).mp hmem).2.1.trans_lt (by linarith)) hkpos
  have hp0 : 0 ≤ p := by
    have hh : (-1 : ℤ) < p := by exact_mod_cast hlow
    omega
  have hp1 : p.toNat < d.n*k := by
    have hh : p < (d.n*k : ℕ) := by exact_mod_cast hupper
    exact_mod_cast (Int.toNat_of_nonneg hp0 ▸ hh)
  refine ⟨⟨p.toNat, hp1⟩, Int.toNat_of_nonneg hp0, ?_⟩
  rw [div_eq_iff (ne_of_gt hkpos)]
  change (p.toNat : ℝ) = _
  rw [← he, ← Int.cast_natCast, Int.toNat_of_nonneg hp0]

private theorem center_sum_height (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h)
    (ξ : Walls d) (a : Am g.S m) {ss : List ℚ} (hs : IsSlopeList d μ m ss)
    (hμ₀ : μ < 0) (hμ₁ : -(1 : ℝ)/(m+1) < μ) {k : ℕ} (hk : k ≤ m) :
    (∑ s ∈ ss.toFinset, if 0 < k ∧ (⌊s*k⌋ : ℚ) = s*k then
      ξ.entry k ⌊s*k⌋ * Complex.exp (-kappa * d.τ * (⌊s*k⌋ : ℤ)^2 / (2 * d.n * k)) *
        TauCeti.circleLaurentCoeff (coeff (m-k) (standardSeries hΩ hh m s a)) 0 1 ⌊s*k⌋
      else 0) = ∑ j : Fin (d.n*k), ξ k j * standardEntry hΩ hh a k j := by
  classical
  by_cases hk0 : k = 0
  · subst k
    simp
  have hp0 : 0 < k := Nat.pos_of_ne_zero hk0
  rw [← sum_filter]
  let S := ss.toFinset.filter fun s : ℚ ↦ 0 < k ∧ (⌊s*k⌋ : ℚ) = s*k
  change (∑ s ∈ S, _) = _
  have repr (s : ℚ) (hS : s ∈ S) :
      ∃ j : Fin (d.n*k), (j.val : ℤ) = ⌊s*k⌋ ∧ (j.val : ℝ) / k = (s : ℝ) :=
    wallHeight_repr hs hμ₀ hμ₁ hk (List.mem_toFinset.mp (mem_filter.mp hS).1) (mem_filter.mp hS).2
  have hcase (j : Fin (d.n*k)) :
      let s : ℚ := (j.val : ℚ)/k
      s ∈ S ∧ ⌊s*k⌋ = (j.val : ℤ) := by
    let s : ℚ := (j.val : ℚ)/k
    have hmul : s*k = (j.val : ℚ) := div_mul_cancel₀ _ (by exact_mod_cast hk0)
    have hfloor : ⌊s*k⌋ = (j.val : ℤ) := by
      rw [hmul]
      exact Int.floor_natCast _
    have hs0 : 0 ≤ (s : ℝ) := by
      simp only [s, Rat.cast_div, Rat.cast_natCast]
      positivity
    have hs1 : (s : ℝ) ≤ μ + d.n := by
      have hh : (j.val : ℝ) + 1 ≤ (d.n : ℝ)*k := by exact_mod_cast Nat.succ_le_of_lt j.isLt
      have hmpos : 0 < (m : ℝ) + 1 := by positivity
      have hkpos : 0 < (k : ℝ) := by exact_mod_cast hp0
      have hk' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
      have hl : -(1 : ℝ) < μ*k := by
        have h' := mul_lt_mul_of_pos_right hμ₁ hkpos
        have h'' : -(1 : ℝ) < (-1 / ((m : ℝ)+1)) * k := by
          rw [div_mul_eq_mul_div]
          apply (lt_div_iff₀ hmpos).mpr
          nlinarith
        exact h''.trans h'
      simp only [s, Rat.cast_div, Rat.cast_natCast]
      apply (div_le_iff₀ hkpos).mpr
      linarith
    have hmem : s ∈ ss := (hs.2 s).mpr (show μ < (s : ℝ) ∧ (s : ℝ) ≤ μ + d.n ∧ hitsDegree m s from
      ⟨hμ₀.trans_le hs0, hs1, k, hp0, hk, j.val, by simpa only [Int.cast_natCast] using hmul⟩)
    refine ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, hp0, ?_⟩, hfloor⟩
    change (⌊s*k⌋ : ℚ) = s*k
    rw [hfloor, hmul, Int.cast_natCast]
  apply sum_bij (fun s hS ↦ (repr s hS).choose)
  · intro s hs
    exact mem_univ _
  · intro s hs t ht he
    have h₁ := (repr s hs).choose_spec.2
    have h₂ := (repr t ht).choose_spec.2
    rw [he, h₂] at h₁
    exact Rat.cast_injective h₁.symm
  · intro j hj
    let s : ℚ := (j.val : ℚ)/k
    refine ⟨s, (hcase j).1, ?_⟩
    have he := (repr s (hcase j).1).choose_spec.1.trans (hcase j).2
    apply Fin.ext
    exact_mod_cast he
  · intro s hs
    let j := (repr s hs).choose
    have hj : (j.val : ℤ) = ⌊s*k⌋ := (repr s hs).choose_spec.1
    have hhj : (j.val : ℝ)/k = (s : ℝ) := (repr s hs).choose_spec.2
    have hentry : ξ.entry k ⌊s*k⌋ = ξ k j := by
      unfold Walls.entry
      rw [← hj, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt), Int.toNat_natCast]
      rw [dite_eq_left j.isLt]
    change _ = ξ k j * standardEntry hΩ hh a k j
    rw [hentry, ← hj, Int.cast_natCast, standardEntry, hhj]
    ring

private theorem pair_at_height (ξ : Walls d) {x : Sections d} (hx : x ∈ Height d m) :
    pair ξ x = ∑ k ∈ range (m+1), ∑ j, ξ k j * x.2 k j := by
  classical
  unfold pair
  exact DFinsupp.sum_of_support_subset (fun k hk ↦ mem_range.mpr (by
    by_contra! h
    exact DFinsupp.mem_support_iff.mp hk (hx k (by omega)))) (fun _ _ ↦ by simp)

/-- The residue pairing with the wall variation is the positive part of the
standard projection. A cut immediately below zero selects the canonical
representative of each residue class up to the pole bound. -/
theorem wall_variation_ct (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h)
    (ξ : Walls d) (a : Am g.S m) {ss : List ℚ} (hs : IsSlopeList d μ m ss)
    (hμ₀ : μ < 0) (hμ₁ : -(1 : ℝ)/(m+1) < μ) :
    transverseCT m (wallVariation h ξ ss * onLog (standardSeries hΩ hh m μ a)) =
      pair ξ (standardProjection hΩ hh m a) := by
  rw [wall_variation_centers hΩ hh ξ a hs]
  simp_rw [transverseCT_wall_term ξ _ m _ (standardSeries_spec hΩ hh _ a).1]
  rw [sum_comm]
  change _ = pair ξ (standardValue hΩ hh a)
  have ht : standardValue hΩ hh a ∈ Height d m := ofHeight_mem d m _ _
  rw [pair_at_height ξ ht]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [center_sum_height hΩ hh ξ a hs hμ₀ hμ₁ hkm]
  simp only [standardValue, ofHeight_apply_le hkm]

theorem wallVariation_entire (h ξ : Walls d) (ss : List ℚ) : Entire (wallVariation h ξ ss) := by
  intro j z
  rw [wallVariation, map_sum]
  have h := Finset.analyticAt_sum ss.toFinset (fun s _ ↦
    entire_wallProduct h (ss.filter fun t ↦ decide (t < s)) (entire_wall ξ s) j z)
  exact h

theorem wallVariation_positive (h ξ : Walls d) (ss : List ℚ) : EqBelow 1 (wallVariation h ξ ss) 0 := by
  have hp (s : ℚ) (tt : List ℚ) : EqBelow 1 (wallProduct h tt (wall ξ s)) 0 := by
    induction tt with
    | nil => exact wall_positive ξ s
    | cons t tt ih =>
      change EqBelow 1 (wallFlow h t (wallProduct h tt (wall ξ s))) 0
      rw [wallFlow_eq_flow]
      exact flow_preserves_order (wall_positive h t) ih
  intro j hj
  rw [wallVariation, map_sum, map_zero]
  exact sum_eq_zero fun s _ ↦ hp s _ j hj

theorem wallVariation_periodic (h ξ : Walls d) (ss : List ℚ) : PeriodicSeries (wallVariation h ξ ss) := by
  have hp (s : ℚ) (tt : List ℚ) : deckPull d (1,0) (wallProduct h tt (wall ξ s)) =
      wallProduct h tt (wall ξ s) := by
    induction tt with
    | nil => exact deckPull_int_wall 1 ξ s
    | cons t tt ih =>
      change deckPull d (1,0) (wallFlow h t (wallProduct h tt (wall ξ s))) = _
      rw [deckPull_int_wallFlow, ih]
      rfl
  intro j z
  simp only [wallVariation, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun s _ ↦ ?_
  simpa only [coeff_deckPull_int, Int.cast_one] using congrFun (congrArg (coeff j) (hp s _)) z

end EllipticNeighborhoods
