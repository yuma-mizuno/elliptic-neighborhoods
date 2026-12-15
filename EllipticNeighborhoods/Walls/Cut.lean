module

public import EllipticNeighborhoods.Walls.NormalForm
public import EllipticNeighborhoods.Walls.Slopes

/-! Moving the cut in a finite-height ordered wall product. -/
public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries

/-- The deck generator increases every slope by the degree of the normal bundle. -/
theorem deckStep_wall {d : Data} (h : Walls d) (s : ℚ) :
    deckPull d (0, 1) (wall h s) = wall h (s + d.n) := by
  ext m z
  let p : ℤ := ⌊s * m⌋
  have hr : (s + (d.n : ℚ)) * m = s * m + (d.n * m : ℕ) := by push_cast; ring
  have hp : (⌊(s + (d.n : ℚ)) * m⌋ : ℤ) = p + (d.n * m : ℕ) := by
    rw [hr, Int.floor_add_natCast]
  have hif : (0 < m ∧ ((p + (d.n * m : ℕ) : ℤ) : ℚ) = (s + d.n) * m) ↔
      (0 < m ∧ (p : ℚ) = s * m) := by
    rw [hr]
    push_cast
    simp
  have hentry : h.entry m (p + (d.n * m : ℕ)) = h.entry m p := by
    unfold Walls.entry
    have hmod : (p + (d.n * m : ℕ)) % (d.n * m : ℕ) = p % (d.n * m : ℕ) := by
      rw [Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]
    rw [hmod]
  rw [coeff_deckStep]
  simp only [wall, coeff_mk, hp, show (⌊s * m⌋ : ℤ) = p by rfl, hif, hentry]
  split_ifs with htest
  · rw [factor_step, ← Complex.exp_mul_natCast, ← mul_assoc, mul_comm _ (h.entry m p),
      mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast htest.1.ne'
    have hn : (d.n : ℂ) ≠ 0 := by exact_mod_cast d.hn.ne'
    field_simp
    ring
  · rw [mul_zero]

theorem deckStep_flow (d : Data) {H F : Series} (hH : Entire H) (hF : Entire F) :
    deckPull d (0, 1) (flow H F) =
      flow (deckPull d (0, 1) H) (deckPull d (0, 1) F) := by
  have hi (k : ℕ) : Entire ((bracket H)^[k] F) := by
    induction k with
    | zero => exact hF
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact entire_bracket hH ih
  have hcomm (k : ℕ) : deckPull d (0, 1) ((bracket H)^[k] F) =
      (bracket (deckPull d (0, 1) H))^[k] (deckPull d (0, 1) F) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        deckStep_bracket d hH (hi k), ih]
  ext m z
  rw [coeff_deckStep]
  simp only [flow, coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_div_assoc, ← coeff_deckStep, hcomm]

theorem deckStep_wallFlow {d : Data} (h : Walls d) (s : ℚ) {F : Series} (hF : Entire F) :
    deckPull d (0, 1) (wallFlow h s F) = wallFlow h (s + d.n) (deckPull d (0, 1) F) := by
  rw [wallFlow_eq_flow, wallFlow_eq_flow, deckStep_flow d (entire_wall h s) hF, deckStep_wall]

/-- The walls traversed when the cut increases to `ν`, before translating them by `n`. -/
@[expose] def cutPrefix (ss : List ℚ) (ν : ℝ) : List ℚ :=
  ss.filter fun s ↦ decide ((s : ℝ) ≤ ν)

private def cutSuffix (ss : List ℚ) (ν : ℝ) : List ℚ :=
  ss.filter fun s ↦ decide (ν < (s : ℝ))

@[expose] def hitsDegree (M : ℕ) (s : ℚ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ ∃ p : ℤ, s * m = (p : ℚ)

private theorem hitsDegree_shift (n M : ℕ) (s : ℚ) : hitsDegree M (s + n) ↔ hitsDegree M s := by
  constructor
  · rintro ⟨m, hm, hmM, p, hp⟩
    refine ⟨m, hm, hmM, p - (n * m : ℕ), ?_⟩
    push_cast
    rw [add_mul] at hp
    linarith
  · rintro ⟨m, hm, hmM, p, hp⟩
    refine ⟨m, hm, hmM, p + (n * m : ℕ), ?_⟩
    push_cast
    rw [add_mul, hp]

private theorem mem_cutPrefix {ss : List ℚ} {ν : ℝ} {s : ℚ} :
    s ∈ cutPrefix ss ν ↔ s ∈ ss ∧ (s : ℝ) ≤ ν := by
  simp [cutPrefix]

private theorem mem_cutSuffix {ss : List ℚ} {ν : ℝ} {s : ℚ} :
    s ∈ cutSuffix ss ν ↔ s ∈ ss ∧ ν < (s : ℝ) := by
  simp [cutSuffix]

private theorem cutList_append {ss : List ℚ} (hs : ss.Pairwise (· < ·)) (ν : ℝ) :
    ss = cutPrefix ss ν ++ cutSuffix ss ν := by
  apply hs.eq_of_mem_iff
  · rw [List.pairwise_append]
    refine ⟨hs.filter _, hs.filter _, fun a ha b hb ↦ ?_⟩
    exact_mod_cast ((mem_cutPrefix.mp ha).2.trans_lt (mem_cutSuffix.mp hb).2)
  · intro s
    rw [List.mem_append, mem_cutPrefix, mem_cutSuffix, ← and_or_left]
    exact ⟨fun hs ↦ ⟨hs, le_or_gt _ _⟩, And.left⟩

private theorem cutList_shift_append {d : Data} {μ ν : ℝ} {M : ℕ} {ss ss' : List ℚ}
    (hss : IsSlopeList d μ M ss) (hss' : IsSlopeList d ν M ss')
    (hμν : μ ≤ ν) (hν : ν ≤ μ + d.n) :
    ss' = cutSuffix ss ν ++ (cutPrefix ss ν).map (fun s : ℚ ↦ s + d.n) := by
  have hprefix := hss.1.filter (fun s : ℚ ↦ decide ((s : ℝ) ≤ ν))
  apply hss'.1.eq_of_mem_iff
  · rw [List.pairwise_append, List.pairwise_map]
    refine ⟨hss.1.filter _, hprefix.imp (fun h ↦ by linarith), fun a ha b hb ↦ ?_⟩
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    have ha' := ((hss.2 a).mp (mem_cutSuffix.mp ha).1).2.1
    have hb' := ((hss.2 b₀).mp (mem_cutPrefix.mp hb₀).1).1
    have h : (a : ℝ) < (b₀ : ℝ) + d.n := by linarith
    exact_mod_cast h
  · intro s
    rw [List.mem_append, mem_cutSuffix, hss'.2]
    constructor
    · rintro ⟨hνs, hsupper, hsM⟩
      by_cases hs : (s : ℝ) ≤ μ + d.n
      · exact Or.inl ⟨(hss.2 s).mpr ⟨hμν.trans_lt hνs, hs, hsM⟩, hνs⟩
      · let t : ℚ := s - d.n
        have hts : t + (d.n : ℚ) = s := sub_add_cancel _ _
        have htupper : (t : ℝ) ≤ ν := by
          change ((s - (d.n : ℚ) : ℚ) : ℝ) ≤ ν
          push_cast
          linarith
        have htlower : μ < (t : ℝ) := by
          change μ < ((s - (d.n : ℚ) : ℚ) : ℝ)
          push_cast
          linarith
        have htM : hitsDegree M t := (hitsDegree_shift d.n M t).mp (hts ▸ hsM)
        exact Or.inr (List.mem_map.mpr ⟨t, mem_cutPrefix.mpr
          ⟨(hss.2 t).mpr ⟨htlower, htupper.trans hν, htM⟩, htupper⟩, hts⟩)
    · rintro (⟨hs, hn⟩ | hs)
      · obtain ⟨_, hu, hm⟩ := (hss.2 s).mp hs
        exact ⟨hn, hu.trans (by linarith), hm⟩
      · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
        obtain ⟨hS, hsν⟩ := mem_cutPrefix.mp hs₀
        obtain ⟨hμ, _, hm⟩ := (hss.2 s₀).mp hS
        refine ⟨?_, ?_, (hitsDegree_shift d.n M s₀).mpr hm⟩
        · push_cast
          linarith
        · push_cast
          linarith

/-- The ordered composition of wall flows, with the rightmost slope acting first. -/
@[expose] def wallProduct {d : Data} (h : Walls d) (ss : List ℚ) (F : Series) : Series :=
  ss.foldr (wallFlow h) F

theorem entire_wallProduct {d : Data} (h : Walls d) (ss : List ℚ) {F : Series}
    (hF : Entire F) : Entire (wallProduct h ss F) := by
  induction ss with
  | nil => exact hF
  | cons s ss ih =>
    change Entire (wallFlow h s (wallProduct h ss F))
    rw [wallFlow_eq_flow]
    exact entire_flow (entire_wall h s) ih (wall_positive h s)

theorem deckStep_wallProduct {d : Data} (h : Walls d) (ss : List ℚ) {F : Series}
    (hF : Entire F) :
    deckPull d (0, 1) (wallProduct h ss F) =
      wallProduct h (ss.map fun s : ℚ ↦ s + d.n) (deckPull d (0, 1) F) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change deckPull d (0, 1) (wallFlow h s (wallProduct h ss F)) =
      wallFlow h (s + d.n) (wallProduct h (ss.map fun t : ℚ ↦ t + d.n) (deckPull d (0, 1) F))
    rw [deckStep_wallFlow h s (entire_wallProduct h ss hF), ih]

private theorem wallProduct_append {d : Data} (h : Walls d) (ss tt : List ℚ) (F : Series) :
    wallProduct h (ss ++ tt) F = wallProduct h ss (wallProduct h tt F) :=
  List.foldr_append

private theorem standardStep_eq_wallProduct {d : Data} (h : Walls d) (ss : List ℚ) (F : Series) :
    standardStep h ss F = wallProduct h ss (deckPull d (0, 1) F) := by
  unfold standardStep wallProduct
  congr 1
  ext m z
  simp [deckPull, Data.shift]

/-- Increasing the cut by at most one deck interval conjugates the standard step
by the product of the walls crossed, in the order of the original cut. -/
theorem standardStep_move_cut {d : Data} {μ ν : ℝ} {M : ℕ} {ss ss' : List ℚ}
    (hss : IsSlopeList d μ M ss) (hss' : IsSlopeList d ν M ss')
    (hμν : μ ≤ ν) (hν : ν ≤ μ + d.n) (h : Walls d) {F : Series} (hF : Entire F) :
    wallProduct h (cutPrefix ss ν) (standardStep h ss' F) =
      standardStep h ss (wallProduct h (cutPrefix ss ν) F) := by
  simp only [standardStep_eq_wallProduct]
  rw [cutList_shift_append hss hss' hμν hν, wallProduct_append,
    deckStep_wallProduct h _ hF, ← wallProduct_append]
  congr 2
  exact (cutList_append hss.1 ν).symm

/-- An arbitrary forward move of the cut is obtained by finitely many moves of at most
one deck interval. The resulting product intertwines the two finite-height steps. -/
theorem standardStep_move_cut_forward {d : Data} {μ ν : ℝ} {M : ℕ} {ss ss' : List ℚ}
    (hss : IsSlopeList d μ M ss) (hss' : IsSlopeList d ν M ss')
    (hμν : μ ≤ ν) (h : Walls d) :
    ∃ tt : List ℚ, tt.Pairwise (· < ·) ∧
      (∀ s : ℚ, s ∈ tt ↔ μ < (s : ℝ) ∧ (s : ℝ) ≤ ν ∧ hitsDegree M s) ∧
      ∀ (F : Series), Entire F →
        wallProduct h tt (standardStep h ss' F) = standardStep h ss (wallProduct h tt F) := by
  have hd : (0 : ℝ) < d.n := by exact_mod_cast d.hn
  obtain ⟨N, hN⟩ := exists_nat_ge ((ν - μ) / (d.n : ℝ))
  have hN' : ν ≤ μ + (N : ℝ) * d.n := by
    have hn := (div_le_iff₀ hd).mp hN
    linarith
  clear hN
  induction N generalizing μ ss with
  | zero =>
    have he : ν = μ := by push_cast at hN'; linarith
    subst ν
    have hs : ss = ss' :=
      hss.1.eq_of_mem_iff hss'.1 fun s ↦ (hss.2 s).trans (hss'.2 s).symm
    subst ss'
    refine ⟨[], List.Pairwise.nil, ?_, fun _ _ ↦ rfl⟩
    intro s
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨hlt, hle, _⟩
    exact (not_lt_of_ge hle) hlt
  | succ N ih =>
    by_cases hclose : ν ≤ μ + d.n
    · refine ⟨cutPrefix ss ν, hss.1.filter _, ?_,
        fun _ hF ↦ standardStep_move_cut hss hss' hμν hclose h hF⟩
      intro s
      rw [mem_cutPrefix, hss.2]
      change (μ < (s : ℝ) ∧ (s : ℝ) ≤ μ + d.n ∧ hitsDegree M s) ∧ (s : ℝ) ≤ ν ↔ _
      exact ⟨fun ⟨⟨hl, _, hd⟩, hu⟩ ↦ ⟨hl, hu, hd⟩,
        fun ⟨hl, hu, hd⟩ ↦ ⟨⟨hl, hu.trans hclose, hd⟩, hu⟩⟩
    · obtain ⟨mid, hmid⟩ := exists_isSlopeList d (μ + d.n) M
      have hforward : μ + d.n ≤ ν := le_of_not_ge hclose
      have hbound : ν ≤ μ + d.n + (N : ℝ) * d.n := by push_cast at hN'; nlinarith
      obtain ⟨tail, htail_sort, htail_mem, htail⟩ := ih hmid hforward hbound
      let head := cutPrefix ss (μ + d.n)
      refine ⟨head ++ tail, ?_, ?_, fun F hF ↦ ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hss.1.filter _, htail_sort, fun a ha b hb ↦ ?_⟩
        exact_mod_cast ((mem_cutPrefix.mp ha).2.trans_lt ((htail_mem b).mp hb).1)
      · intro s
        rw [List.mem_append, htail_mem, show s ∈ head ↔ _ from mem_cutPrefix, hss.2]
        change ((μ < (s : ℝ) ∧ (s : ℝ) ≤ μ + d.n ∧ hitsDegree M s) ∧ (s : ℝ) ≤ μ + d.n) ∨
          (μ + d.n < (s : ℝ) ∧ (s : ℝ) ≤ ν ∧ hitsDegree M s) ↔ _
        constructor
        · rintro (⟨⟨hl, hu, hd⟩, _⟩ | ⟨hl, hu, hdeg⟩)
          · exact ⟨hl, hu.trans hforward, hd⟩
          · exact ⟨by linarith, hu, hdeg⟩
        · rintro ⟨hl, hu, hdeg⟩
          by_cases hs : (s : ℝ) ≤ μ + d.n
          · exact Or.inl ⟨⟨hl, hs, hdeg⟩, hs⟩
          · exact Or.inr ⟨lt_of_not_ge hs, hu, hdeg⟩
      · rw [wallProduct_append, wallProduct_append, htail _ hF]
        exact standardStep_move_cut hss hmid (by linarith) le_rfl h
          (entire_wallProduct h tail hF)

end EllipticNeighborhoods
