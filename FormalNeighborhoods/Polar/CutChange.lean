module

public import FormalNeighborhoods.Polar.Deck.Flow
public import FormalNeighborhoods.Polar.Periodic
public import FormalNeighborhoods.Polar.Variation

/-!
# Changing the slope cut for polar lifts

The walls between the two cuts intertwine their standard actions. This relates finite slope prefixes and transfers the existence of full lifts between cuts.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

variable {d : Data} {μ ν : ℝ} {M : ℕ}

/-- The part of the ordered slope list at or below the new cut. -/
def cutPrefix (ν : ℝ) (ss : List ℚ) : List ℚ :=
  ss.filter (fun s ↦ @decide ((s : ℝ) ≤ ν) (Classical.propDecidable _))

private def cutSuffix (ν : ℝ) (ss : List ℚ) : List ℚ :=
  ss.filter (fun s ↦ @decide (ν < (s : ℝ)) (Classical.propDecidable _))

@[simp] theorem mem_cutPrefix {s : ℚ} {ss : List ℚ} :
    s ∈ cutPrefix ν ss ↔ s ∈ ss ∧ (s : ℝ) ≤ ν := by simp [cutPrefix]

private theorem mem_suffix {s : ℚ} {ss : List ℚ} :
    s ∈ cutSuffix ν ss ↔ s ∈ ss ∧ ν < (s : ℝ) := by simp [cutSuffix]

private theorem prefix_append_suffix {ss : List ℚ} (hs : ss.Pairwise (· < ·)) :
    cutPrefix ν ss ++ cutSuffix ν ss = ss := by
  refine List.Pairwise.eq_of_mem_iff ?_ hs ?_
  · refine List.pairwise_append.mpr ⟨hs.filter _, hs.filter _, ?_⟩
    intro r hr s ht
    exact_mod_cast ((mem_cutPrefix.mp hr).2.trans_lt (mem_suffix.mp ht).2)
  · intro s
    rw [List.mem_append, mem_cutPrefix, mem_suffix]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ (le_or_gt (s : ℝ) ν).imp (And.intro h) (And.intro h)⟩

private theorem hitsDegree_add_nat (N : ℕ) (s : ℚ) : HitsDegree M (s + N) ↔ HitsDegree M s := by
  constructor
  · rintro ⟨m, hm, hmM, p, hp⟩
    refine ⟨m, hm, hmM, p - ((N * m : ℕ) : ℤ), ?_⟩
    push_cast
    rw [add_mul] at hp
    linarith
  · rintro ⟨m, hm, hmM, p, hp⟩
    refine ⟨m, hm, hmM, p + ((N * m : ℕ) : ℤ), ?_⟩
    push_cast
    rw [add_mul, hp]

private theorem rotate_isSlopeList {ss : List ℚ} (hs : IsSlopeList d μ M ss)
    (hμν : μ ≤ ν) (hν : ν ≤ μ + d.n) :
    IsSlopeList d ν M (cutSuffix ν ss ++ (cutPrefix ν ss).map (fun r : ℚ ↦ r + d.n)) := by
  refine ⟨List.pairwise_append.mpr ⟨hs.1.filter _, ?_, ?_⟩, fun s ↦ ?_⟩
  · rw [List.pairwise_map]
    exact (hs.1.filter _).imp (fun hr ↦ add_lt_add_left hr _)
  · intro r hr s ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    have hr' := (hs.2 r).1 (mem_suffix.mp hr).1
    have hq' := (hs.2 q).1 (mem_cutPrefix.mp hq).1
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    linarith
  · rw [List.mem_append, mem_suffix, List.mem_map]
    constructor
    · rintro (⟨hr, hlt⟩ | ⟨r, hr, rfl⟩)
      · obtain ⟨_, hu, hM⟩ := (hs.2 _).1 hr
        exact ⟨hlt, by linarith, hM⟩
      · obtain ⟨hl, _, hM⟩ := (hs.2 r).1 (mem_cutPrefix.mp hr).1
        refine ⟨?_, ?_, (hitsDegree_add_nat _ _).mpr hM⟩
        · push_cast; linarith
        · push_cast; exact add_le_add_left (mem_cutPrefix.mp hr).2 _
    · rintro ⟨hl, hu, hM⟩
      by_cases h : (s : ℝ) ≤ μ + d.n
      · exact Or.inl ⟨(hs.2 _).2 ⟨hμν.trans_lt hl, h, hM⟩, hl⟩
      · let r := s - (d.n : ℚ)
        have hr : r + (d.n : ℚ) = s := sub_add_cancel _ _
        have hR : (r : ℝ) = (s : ℝ) - d.n := by simp [r]
        have hM' := (hitsDegree_add_nat d.n r).mp (by rwa [hr])
        refine Or.inr ⟨r, mem_cutPrefix.mpr ⟨(hs.2 r).mpr ⟨?_, ?_, hM'⟩, ?_⟩, hr⟩
        · linarith
        · linarith
        · linarith

theorem cutPrefix_depth {ν : ℝ} {M N : ℕ} {ss tt : List ℚ}
    (hs : IsSlopeList d μ M ss) (ht : IsSlopeList d μ N tt) (hNM : N ≤ M) :
    letI := Classical.decPred (HitsDegree N)
    (cutPrefix ν ss).filter (fun s ↦ decide (HitsDegree N s)) = cutPrefix ν tt := by
  classical
  have he := (hs.filter_hitsDegree hNM).eq ht
  simp only [← he, cutPrefix, List.filter_filter]
  congr 1
  funext s
  exact Bool.and_comm _ _

private abbrev applyWalls (h : Walls d) (ss : List ℚ) (a : ℕ) (F : Series) : Series :=
  ss.foldr (fun s ↦ poleFlow a (wall h s)) F

private theorem applyWalls_append (h : Walls d) (ss tt : List ℚ) (a : ℕ) (F : Series) :
    applyWalls h (ss ++ tt) a F = applyWalls h ss a (applyWalls h tt a F) := by
  simp only [applyWalls, List.foldr_append]

private theorem applyWalls_entire (h : Walls d) (ss : List ℚ) (a : ℕ) {F : Series}
    (hF : Entire F) : Entire (applyWalls h ss a F) := by
  induction ss with
  | nil => exact hF
  | cons s ss ih => exact (entire_wall h s).poleFlow ih a

private theorem applyWalls_periodic (h : Walls d) (ss : List ℚ) (a : ℕ) {F : Series}
    (hF : PeriodicSeries F) : PeriodicSeries (applyWalls h ss a F) := by
  induction ss with
  | nil => exact hF
  | cons s ss ih => exact (periodic_wall h s).poleFlow ih a

private theorem applyWalls_agree (h : Walls d) (ss : List ℚ) (a : ℕ) {F G : Series}
    {N : ℕ} (hFG : AgreeBelow N F G) : AgreeBelow N (applyWalls h ss a F) (applyWalls h ss a G) :=
  foldr_flow_agree poleDerivative a N hFG (wall h) (wall h) (fun _ _ _ ↦ rfl) ss

private theorem applyWalls_coeff_zero (h : Walls d) (ss : List ℚ) (a : ℕ) (F : Series) :
    coeff 0 (applyWalls h ss a F) = coeff 0 F := by
  have he := foldr_coeff_zero poleDerivative a F (ss.map (wall h))
  rw [List.foldr_map] at he
  exact he

private theorem applyWalls_filter (h : Walls d) (a N : ℕ) (F : Series) (ss : List ℚ) :
    letI := Classical.decPred (HitsDegree N)
    AgreeBelow (N + 1) (applyWalls h ss a F)
      (applyWalls h (ss.filter fun s ↦ decide (HitsDegree N s)) a F) := by
  classical
  induction ss with
  | nil => intro j hj; rfl
  | cons s ss ih =>
    by_cases hs : HitsDegree N s
    · simp only [List.filter_cons, hs, decide_true, ite_true, List.foldr_cons]
      exact AgreeBelow.flow (D := poleDerivative) (a := a) (fun _ _ ↦ rfl) ih
    · simp only [List.filter_cons, hs, decide_false, Bool.false_eq_true, ite_false, List.foldr_cons]
      have he := (wall_agree_zero_of_not_hitsDegree h s hs).flow (D := poleDerivative) (a := a) ih
      rw [zero_flow poleDerivative poleDerivative_zero] at he
      exact he

private theorem deckNumerator_applyWalls (h : Walls d) (ss : List ℚ) (a : ℕ) {F : Series}
    (hF : Entire F) : deckNumerator d a (applyWalls h ss a F) =
      applyWalls h (ss.map fun s ↦ s + d.n) a (deckNumerator d a F) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.foldr_cons, List.map_cons]
    rw [deckNumerator_poleFlow a (entire_wall h s) (applyWalls_entire h ss a hF), deckNumerator_wall, ih]

/-- The ordered flows between the cuts intertwine their standard actions on entire series. -/
theorem standardStep_cutPrefix (h : Walls d) {ss tt : List ℚ} (hs : IsSlopeList d μ M ss)
    (ht : IsSlopeList d ν M tt) (hμν : μ ≤ ν) (hν : ν ≤ μ + d.n) {F : Series} (eF : Entire F) :
    standardStep h ss (wallPrefix h (cutPrefix ν ss) F) =
      wallPrefix h (cutPrefix ν ss) (standardStep h tt F) := by
  let A := cutPrefix ν ss
  let B := cutSuffix ν ss
  have hNew := ht.eq (rotate_isSlopeList hs hμν hν)
  have hOld : ss = A ++ B := (prefix_append_suffix hs.1).symm
  change applyWalls h ss 0 (deckNumerator d 0 (applyWalls h A 0 F)) =
    applyWalls h A 0 (applyWalls h tt 0 (deckNumerator d 0 F))
  rw [deckNumerator_applyWalls h A 0 eF, hOld, hNew, applyWalls_append, applyWalls_append]

private theorem change_cut_finite {h : Walls d} {ss : List ℚ} (hs : IsSlopeList d μ M ss)
    (hμν : μ ≤ ν) (hν : ν ≤ μ + d.n) {a : ℕ} {F : Series} (eF : Entire F)
    (hF : ∀ tt, IsSlopeList d ν M tt → AgreeBelow (M + 1) (poleStandardStep h tt a F) F) :
    let U := applyWalls h (cutPrefix ν ss) a F
    AgreeBelow (M + 1) (poleStandardStep h ss a U) U := by
  let A := cutPrefix ν ss
  let B := cutSuffix ν ss
  have hNew := hF _ (rotate_isSlopeList hs hμν hν)
  have hOld : ss = A ++ B := (prefix_append_suffix hs.1).symm
  change AgreeBelow (M + 1) (applyWalls h ss a (deckNumerator d a (applyWalls h A a F)))
    (applyWalls h A a F)
  rw [deckNumerator_applyWalls h A a eF, hOld, applyWalls_append]
  change AgreeBelow (M + 1) (applyWalls h (B ++ A.map (fun s : ℚ ↦ s + d.n)) a (deckNumerator d a F)) F at hNew
  rw [applyWalls_append] at hNew
  exact applyWalls_agree h A a hNew

/-- Decreasing the cut by at most one deck window transports a pole numerator and preserves its
leading coefficient. -/
theorem IsPoleNumerator.change_cut_step {h : Walls d} {a : ℕ} {F : Series}
    (hF : IsPoleNumerator h ν a F) (hμν : μ ≤ ν) (hν : ν ≤ μ + d.n) :
    ∃ U, IsPoleNumerator h μ a U ∧ coeff 0 U = coeff 0 F := by
  classical
  let ss (M : ℕ) := (exists_isSlopeList d μ M).choose
  have hss (M : ℕ) : IsSlopeList d μ M (ss M) := (exists_isSlopeList d μ M).choose_spec
  let V (M : ℕ) := applyWalls h (cutPrefix ν (ss M)) a F
  let U := PowerSeries.mk fun j ↦ coeff j (V j)
  have hV (M : ℕ) : AgreeBelow (M + 1) U (V M) := by
    intro j hj
    rw [coeff_mk]
    have hEq := ((hss M).filter_hitsDegree (Nat.lt_succ_iff.mp hj)).eq (hss j)
    have hFilter : (cutPrefix ν (ss M)).filter (fun s ↦ decide (HitsDegree j s)) = cutPrefix ν (ss j) := by
      simp only [← hEq, cutPrefix, List.filter_filter]
      congr 1
      funext s
      exact Bool.and_comm _ _
    have he := applyWalls_filter h a j F (cutPrefix ν (ss M))
    rw [hFilter] at he
    exact (he j (Nat.lt_succ_self j)).symm
  refine ⟨U, ⟨?_, ?_, fun M tt ht ↦ ?_⟩, ?_⟩
  · intro j z
    rw [coeff_mk]
    exact applyWalls_entire h _ a hF.1 j z
  · intro j
    rw [coeff_mk]
    exact applyWalls_periodic h _ a hF.2.1 j
  · have htt := ht.eq (hss M)
    subst tt
    have he := change_cut_finite (hss M) hμν hν hF.1
      (fun ll hl ↦ PowerSeries.jet_eq_jet_iff.mp (hF.2.2 M ll hl))
    apply PowerSeries.jet_eq_jet_iff.mpr
    intro j hj
    rw [poleStandardStep_input_agree h (ss M) a (M + 1) (hV M) j hj, he j hj, hV M j hj]
  · rw [coeff_mk, applyWalls_coeff_zero]

/-- The existence of a lift for every leading theta section at a given height persists when the
cut decreases. -/
theorem LiftsAt.of_le_cut {h : Walls d} {a : ℕ} (hL : LiftsAt h ν a) (hμν : μ ≤ ν) :
    LiftsAt h μ a := by
  have hstep {r s : ℝ} (hL' : LiftsAt h s a) (hrs : r ≤ s) (hs : s ≤ r + d.n) : LiftsAt h r a := by
    intro f
    obtain ⟨U, hU, hUf⟩ := hL' f
    obtain ⟨V, hV, hVU⟩ := hU.change_cut_step hrs hs
    exact ⟨V, hV, hVU.trans hUf⟩
  have hn : (0 : ℝ) < d.n := by exact_mod_cast d.hn
  obtain ⟨N, hN⟩ := exists_nat_ge ((ν - μ) / (d.n : ℝ))
  have hνN : ν ≤ μ + N * d.n := by linarith [(div_le_iff₀ hn).mp hN]
  clear hN
  induction N generalizing ν with
  | zero =>
    have he : ν = μ := le_antisymm (by simpa using hνN) hμν
    exact he ▸ hL
  | succ N ih =>
    by_cases hs : ν ≤ μ + d.n
    · exact hstep hL hμν hs
    · let r := ν - (d.n : ℝ)
      have hr : LiftsAt h r a := hstep hL (by dsimp [r]; linarith) (by dsimp [r]; ring_nf; rfl)
      exact ih hr (by dsimp [r]; linarith) (by dsimp [r]; push_cast at hνN; linarith)

theorem LiftsThrough.of_le_cut {h : Walls d} {a : ℕ} (hL : LiftsThrough h ν a) (hμν : μ ≤ ν) :
    LiftsThrough h μ a := fun j hj hja ↦ (hL j hj hja).of_le_cut hμν

end FormalNeighborhoods
