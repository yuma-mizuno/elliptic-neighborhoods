module

public import FormalNeighborhoods.Polar.Flow.Pairing
public import FormalNeighborhoods.Polar.Graded

/-!
# The slope formula for the standard projection

A Gaussian-normalized Fourier coefficient after the inverse flows up to a slope recovers the corresponding coordinate of the polar projection.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

variable {d : Data} {μ : ℝ} {M k : ℕ} {ss : List ℚ}

private theorem wallPrefix_residue_adjoint (h : Walls d) (ss : List ℚ) (M : ℕ) {G F : Series}
    (eG : Entire G) (pG : PeriodicSeries G) (eF : Entire F) (pF : PeriodicSeries F) :
    transverseCT M (wallPrefix h ss G * F) = transverseCT M
      (G * ss.foldl (fun U s ↦ poleFlow M (-wall h s) U) F) := by
  have hE (tt : List ℚ) : Entire (wallPrefix h tt G) := by
    induction tt with
    | nil => exact eG
    | cons s tt ih => exact (entire_wall h s).poleFlow ih 0
  have hP (tt : List ℚ) : PeriodicSeries (wallPrefix h tt G) := by
    induction tt with
    | nil => exact pG
    | cons s tt ih => exact (periodic_wall h s).poleFlow ih 0
  induction ss generalizing F with
  | nil => rfl
  | cons s ss ih =>
    change transverseCT M (poleFlow 0 (wall h s) (wallPrefix h ss G) * F) = _
    rw [poleFlow_residue_adjoint M (entire_wall h s) (periodic_wall h s) (coeff_wall_zero h s)
      (hE ss) (hP ss) eF pF]
    exact ih ((entire_wall h s).neg.poleFlow eF M) ((periodic_wall h s).neg.poleFlow pF M)

private theorem liftCoeff_wall (h : Walls d) (s : ℚ) :
    liftCoeff poleDerivative (wall h s) = -(s : ℂ) • euler (wall h s) := by
  apply PowerSeries.ext
  intro j
  rw [liftCoeff, coeff_mk, coeff_smul, coeff_euler]
  funext z
  unfold poleDerivative
  rw [wall, coeff_mk]
  by_cases hj : 0 < j ∧ (↑⌊s * j⌋ : ℚ) = s * j
  · simp only [hj, and_self, ite_true, Pi.smul_apply, Pi.mul_apply, Pi.natCast_apply, smul_eq_mul]
    let p : ℤ := ⌊s * j⌋
    let A : ℂ := d.τ * (p : ℂ)^2 / (2 * d.n * j)
    have hp : (p : ℂ) = (s : ℂ) * j := by exact_mod_cast hj.2
    have hExp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-kappa * (A + p * w)))
        (-kappa * p * Complex.exp (-kappa * (A + p * z))) z := by
      have h := ((((hasDerivAt_id z).const_mul (p : ℂ)).const_add A).const_mul (-kappa)).cexp
      simpa only [id_eq, mul_one, mul_comm (Complex.exp _)] using h
    rw [(hExp.const_mul (h.entry j p)).deriv]
    have hκ : kappa ≠ 0 := by
      unfold kappa
      exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    change h.entry j p * (-kappa * p * Complex.exp (-kappa * (A + p * z))) / kappa =
      -(s : ℂ) * (↑j * (h.entry j p * Complex.exp (-kappa * (A + p * z))))
    rw [show -kappa * (p : ℂ) = -kappa * ((s : ℂ) * j) by rw [hp]]
    field_simp
  · simp [hj]

private theorem poleFlow_own_slope (h ξ : Walls d) (s : ℚ) :
    poleFlow 0 (wall h s) (wall ξ s) = wall ξ s := by
  have he : ad poleDerivative 0 (wall h s) (wall ξ s) = 0 := by
    rw [ad, liftCoeff_wall, liftCoeff_wall, zero_smul, sub_zero, mul_smul_comm, smul_mul_assoc, sub_self]
  have hzero : ad poleDerivative 0 (wall h s) 0 = 0 := by
    have hl : liftCoeff poleDerivative (0 : Series) = 0 := by
      ext j z
      simp [liftCoeff, poleDerivative_zero]
    simp [ad, hl, euler]
  have hIter (i : ℕ) : (ad poleDerivative 0 (wall h s))^[i + 1] (wall ξ s) = 0 := by
    rw [Function.iterate_succ_apply, he]
    exact Function.iterate_fixed hzero i
  apply PowerSeries.ext
  intro j
  change coeff j (flow poleDerivative 0 (wall h s) (wall ξ s)) = _
  rw [coeff_flow, Finset.sum_range_succ']
  simp [hIter]

private theorem atom_entry_of_ne_degree (j : Fin (d.n*k)) {m : ℕ} (hm : m ≠ k) (p : ℤ) :
    (atom (d := d) k j).entry m p = 0 := by
  simp [Walls.entry, atom, Pi.single_eq_of_ne hm]

private theorem atom_entry_at_degree (j : Fin (d.n*k)) (p : ℤ) :
    (atom (d := d) k j).entry k p = if p % ((d.n*k : ℕ) : ℤ) = (j.val : ℤ) then 1 else 0 := by
  have hN : (0 : ℤ) < ((d.n * k : ℕ) : ℤ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hn := Int.emod_nonneg p hN.ne'
  have hh : (p % ((d.n * k : ℕ) : ℤ)).toNat < d.n * k := by
    have he := Int.emod_lt_of_pos p hN
    rw [← Int.toNat_of_nonneg hn] at he
    exact_mod_cast he
  rw [Walls.entry, dite_eq_left hh, atom, Pi.single_eq_same, Pi.single_apply]
  have he : (⟨(p % ((d.n*k : ℕ) : ℤ)).toNat, hh⟩ : Fin (d.n*k)) = j ↔
      p % ((d.n*k : ℕ) : ℤ) = (j.val : ℤ) := by
    rw [Fin.ext_iff]
    constructor
    · intro he
      change (p % ((d.n*k : ℕ) : ℤ)).toNat = j.val at he
      rw [← Int.toNat_of_nonneg hn, he]
    · intro he
      change (p % ((d.n*k : ℕ) : ℤ)).toNat = j.val
      rw [he, Int.toNat_natCast]
  simp only [he]

private def modeFun (d : Data) (k : ℕ) (p : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (-kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * k) + p * z))

private theorem wall_atom_at (hk : 0 < k) (j : Fin (d.n*k)) (p : ℤ)
    (hp : p % ((d.n*k : ℕ) : ℤ) = (j.val : ℤ)) :
    wall (atom (d := d) k j) ((p : ℚ) / k) = monomial k (modeFun d k p) := by
  ext m z
  rw [wall, coeff_mk, coeff_monomial]
  by_cases hm : m = k
  · subst m
    have hK : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    simp only [div_mul_cancel₀ _ hK, Int.floor_intCast, hk, and_self, ite_true, modeFun,
      atom_entry_at_degree, hp, one_mul]
  · simp only [hm, ↓reduceIte, Pi.zero_apply]
    split_ifs <;> simp [atom_entry_of_ne_degree j hm]

private theorem wall_atom_off (hs : IsSlopeList d μ M ss) (hk : 0 < k) (p : ℤ)
    (lo : μ < (p : ℝ) / k) (hi : (p : ℝ) / k ≤ μ + d.n)
    (j : Fin (d.n*k)) (hp : p % ((d.n*k : ℕ) : ℤ) = (j.val : ℤ))
    (s : ℚ) (hss : s ∈ ss) (hne : s ≠ (p : ℚ) / k) : wall (atom (d := d) k j) s = 0 := by
  ext m z
  simp only [wall, coeff_mk, map_zero, Pi.zero_apply]
  by_cases hm : m = k
  · subst m
    let r : ℤ := ⌊s * k⌋
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    split_ifs with hActive
    · have hR : (r : ℝ) = (s : ℝ) * k := by exact_mod_cast hActive.2
      have hbounds := (hs.2 s).mp hss
      have hmod : ¬ r % ((d.n*k : ℕ) : ℤ) = (j.val : ℤ) := by
        intro hr
        have he := eq_of_wall_index (μ := μ) hk j hp hr ((lt_div_iff₀ hkR).mp lo)
          ((div_le_iff₀ hkR).mp hi) ((mul_lt_mul_of_pos_right hbounds.1 hkR).trans_eq hR.symm)
          (hR.trans_le (mul_le_mul_of_nonneg_right hbounds.2.1 hkR.le))
        exact hne ((eq_div_iff hkQ).mpr
          (hActive.2.symm.trans (congrArg (fun y : ℤ ↦ (y : ℚ)) he.symm)))
      rw [atom_entry_at_degree, ite_eq_right hmod, zero_mul]
    · rfl
  · split_ifs <;> simp [atom_entry_of_ne_degree j hm]

private theorem filter_le_eq_filter_lt_append {ss : List ℚ} {q : ℚ}
    (hs : ss.Pairwise (· < ·)) (hq : q ∈ ss) :
    ss.filter (fun s ↦ decide (s ≤ q)) = ss.filter (fun s ↦ decide (s < q)) ++ [q] := by
  refine List.Pairwise.eq_of_mem_iff (hs.filter _) ?_ ?_
  · refine List.pairwise_append.mpr ⟨hs.filter _, by simp, ?_⟩
    intro r hr s ht
    obtain rfl : s = q := by simpa using ht
    simpa using (List.mem_filter.mp hr).2
  · intro s
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_singleton]
    constructor
    · rintro ⟨ht, hle⟩
      exact (lt_or_eq_of_le hle).imp (And.intro ht) id
    · rintro (⟨ht, hlt⟩ | rfl)
      · exact ⟨ht, hlt.le⟩
      · exact ⟨hq, le_rfl⟩

private theorem residue_modeFun (hk : k ≤ M) (p : ℤ) (W : Series) :
    transverseCT M (monomial k (modeFun d k p) * W) =
      TauCeti.twistedFourierCoeff 0 (coeff (M-k) W) p /
        Complex.exp (kappa * d.τ * (p : ℂ)^2 / (2 * d.n * k)) := by
  rw [transverseCT, monomial_eq_C_mul_X_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_left hk, TauCeti.twistedFourierCoeff_eq_integral]
  rw [div_eq_mul_inv, ← Complex.exp_neg, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [modeFun, Pi.mul_apply, Complex.ofReal_zero, add_zero]
  rw [show -kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * k) + p * (t : ℂ)) =
      -(kappa * d.τ * (p : ℂ)^2 / (2 * d.n * k)) +
        -2 * Real.pi * Complex.I * p * (t : ℂ) by unfold kappa; ring,
    Complex.exp_add]
  ring

/-- The theta coordinate at an index is the normalized Fourier coefficient after undoing the wall
flows up to its slope. -/
theorem standard_slope {h : Walls d} {μ : ℝ} {M k : ℕ} {ss : List ℚ}
    (hs : IsSlopeList d μ M ss) {F : Series} (hF : IsPolarClass h μ M F)
    {x : ThetaVector d.n M} (hx : IsStandardValue h M ss F x)
    (hk : 0 < k) (hle : k ≤ M) (p : ℤ)
    (lo : μ < (p : ℝ) / k) (hi : (p : ℝ) / k ≤ μ + d.n) :
    let W := (ss.filter fun s ↦ decide (s ≤ (p : ℚ) / k)).foldl
      (fun U s ↦ poleFlow M (-wall h s) U) F
    ∀ j : Fin (d.n*k), p % (↑(d.n*k) : ℤ) = j.val →
      x.2 ⟨⟨k, Nat.lt_succ_of_le hle⟩, j⟩ =
        TauCeti.twistedFourierCoeff 0 (coeff (M-k) W) p /
          Complex.exp (kappa * d.τ * (p : ℂ)^2 / (2 * d.n * k)) := by
  classical
  intro W j hj
  let q : ℚ := (p : ℚ) / k
  let G := wall (atom (d := d) k j) q
  let tt := ss.filter (fun s ↦ decide (s < q))
  let F₀ := tt.foldl (fun U s ↦ poleFlow M (-wall h s) U) F
  have hq : q ∈ ss := (hs.2 q).mpr ⟨by dsimp only [q]; exact_mod_cast lo, by dsimp only [q]; exact_mod_cast hi,
    k, hk, hle, p, div_mul_cancel₀ _ (by exact_mod_cast hk.ne')⟩
  have hW : W = poleFlow M (-wall h q) F₀ := by
    dsimp only [W, F₀]
    change (ss.filter fun s ↦ decide (s ≤ q)).foldl _ _ = _
    rw [filter_le_eq_filter_lt_append hs.1 hq, List.foldl_append]
    rfl
  have hVar : wallVariation h (atom (d := d) k j) ss = wallPrefix h tt G := by
    unfold wallVariation
    rw [Finset.sum_eq_single q]
    · rfl
    · intro s hss hne
      rw [wall_atom_off hs hk p lo hi j hj s (List.mem_toFinset.mp hss) hne]
      apply PowerSeries.ext
      intro n
      exact wallPrefix_zero_jet h _ (fun _ _ ↦ rfl) n (Nat.lt_succ_self n)
    · exact fun hn ↦ (hn (List.mem_toFinset.mpr hq)).elim
  have hF₀ : Entire F₀ ∧ PeriodicSeries F₀ := by
    have hFold (ll : List ℚ) {U : Series} (eU : Entire U) (pU : PeriodicSeries U) :
        Entire (ll.foldl (fun X s ↦ poleFlow M (-wall h s) X) U) ∧
          PeriodicSeries (ll.foldl (fun X s ↦ poleFlow M (-wall h s) X) U) := by
      induction ll generalizing U with
      | nil => exact ⟨eU, pU⟩
      | cons s ll ih =>
        exact ih ((entire_wall h s).neg.poleFlow eU M) ((periodic_wall h s).neg.poleFlow pU M)
    exact hFold tt hF.1 hF.2.1
  rw [← pair_atom hle j x, hx.2, hVar,
    wallPrefix_residue_adjoint h tt M (entire_wall _ _) (periodic_wall _ _) hF.1 hF.2.1]
  have hEqual := poleFlow_residue_adjoint M (entire_wall h q) (periodic_wall h q) (coeff_wall_zero h q)
    (entire_wall (atom (d := d) k j) q) (periodic_wall (atom (d := d) k j) q) hF₀.1 hF₀.2
  rw [poleFlow_own_slope] at hEqual
  rw [hEqual, ← hW, wall_atom_at hk j p hj]
  exact residue_modeFun hle p W

end FormalNeighborhoods
