module

public import FormalNeighborhoods.Polar.Wall.Difference

/-! The wall variation in a finite jet. Adding rays of higher denominator
does not change that jet. On the top row only the linear term contributes. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open PowerSeries WallConstantTerm
variable {d : Data} {μ : ℝ} {M N : ℕ}

/-- The composite of the listed wall flows at pole order zero. -/
def wallPrefix (h : Walls d) (ss : List ℚ) (U : Series) :=
  ss.foldr (fun t ↦ poleFlow 0 (wall h t)) U

private theorem poleD_zero : poleDerivative 0 = 0 := by
  funext z
  simp [poleDerivative]

private theorem poleFlow_zero_input (H : Series) : poleFlow 0 H 0 = 0 := by
  have hl : liftCoeff poleDerivative 0 = 0 := by ext n; simp [liftCoeff, poleD_zero]
  have had : ad poleDerivative 0 H 0 = 0 := by simp [ad, hl, euler]
  have hit (i : ℕ) : (ad poleDerivative 0 H)^[i] 0 = 0 :=
    Function.iterate_fixed had i
  apply PowerSeries.ext
  intro j
  change coeff j (flow poleDerivative 0 H 0) = _
  simp [coeff_flow, hit]

theorem wallPrefix_zero_jet (h : Walls d) (ss : List ℚ) {U : Series}
    (hU : AgreeBelow M U 0) : AgreeBelow M (wallPrefix h ss U) 0 := by
  induction ss with
  | nil => exact hU
  | cons s ss ih =>
    have e := AgreeBelow.flow (D := poleDerivative) (a := 0)
      (show AgreeBelow M (wall h s) (wall h s) from fun _ _ ↦ rfl) ih
    change AgreeBelow M (wallPrefix h (s::ss) U) (poleFlow 0 (wall h s) 0) at e
    rwa [poleFlow_zero_input] at e

theorem wallPrefix_top (h : Walls d) (ss : List ℚ) {U : Series} (hm : 0 < M)
    (hU : AgreeBelow M U 0) : coeff M (wallPrefix h ss U) = coeff M U := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have e := coeff_flow_difference poleDerivative poleD_zero 0 hm
      (show AgreeBelow M (wall h s) (wall h s) from fun _ _ ↦ rfl)
      (wallPrefix_zero_jet h ss hU) (coeff_wall_zero h s) (coeff_wall_zero h s)
    change coeff M (wallPrefix h (s::ss) U) - coeff M (poleFlow 0 (wall h s) 0) = _ at e
    simpa only [poleFlow_zero_input, map_zero, sub_zero, sub_self, mul_zero,
      zero_mul, add_zero, ih] using e

theorem wallPrefix_filter (h : Walls d) (ss : List ℚ) (U : Series) :
    letI := Classical.decPred (HitsDegree M)
    AgreeBelow (M+1) (wallPrefix h ss U)
      (wallPrefix h (ss.filter fun s ↦ decide (HitsDegree M s)) U) := by
  classical
  induction ss with
  | nil => exact fun _ _ ↦ rfl
  | cons s ss ih =>
    by_cases hs : HitsDegree M s
    · simp only [List.filter_cons, decide_eq_true hs, ↓reduceIte]
      exact AgreeBelow.flow (D := poleDerivative) (a := 0)
        (show AgreeBelow (M+1) (wall h s) (wall h s) from fun _ _ ↦ rfl) ih
    · simp only [List.filter_cons, decide_eq_false hs, Bool.false_eq_true, ↓reduceIte]
      have e := (wall_agree_zero_of_not_hitsDegree h _ hs).flow (D := poleDerivative) (a := 0) ih
      rw [zero_flow poleDerivative poleD_zero] at e
      exact e

theorem wallVariation_depth (h ξ : Walls d) {ss ts : List ℚ}
    (hs : IsSlopeList d μ M ss) (ht : IsSlopeList d μ N ts) (hm : M ≤ N) :
    AgreeBelow (M+1) (wallVariation h ξ ts) (wallVariation h ξ ss) := by
  classical
  have ef := (ht.filter_hitsDegree hm).eq hs
  subst ss
  intro j hj
  rw [wallVariation, wallVariation, map_sum, map_sum]
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun s he ↦ List.mem_toFinset.mpr
    (List.mem_filter.mp (List.mem_toFinset.mp he)).1) ?_ ?_
  · intro s hs
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hs
    have hh : ¬HitsDegree M s := fun e ↦ h₂ (List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_toFinset.mp h₁, decide_eq_true e⟩))
    exact (wallPrefix_zero_jet h _ (wall_agree_zero_of_not_hitsDegree ξ _ hh) j hj).trans (map_zero _)
  · intro s _
    have e := wallPrefix_filter (M := M) h (ts.filter fun t ↦ decide (t < s)) (wall ξ s) j hj
    simpa only [List.filter_filter, Bool.and_comm, wallPrefix] using e.symm

theorem wallVariation_top (h ξ : Walls d) {ss : List ℚ}
    (hs : IsSlopeList d μ M ss) (hm : 0 < M) (low : ∀ a < M, ξ a = 0)
    (F : Series) (hf : coeff 0 F ∈ ThetaPiece d M) :
    transverseCT M (wallVariation h ξ ss * F) = wallValue ξ M ⟨_,hf⟩ := by
  have hw (s : ℚ) : AgreeBelow M (wall ξ s) 0 := by
    intro a ha
    funext z
    simp [wall, Walls.entry, low a ha]
  let V (s : ℚ) := wallPrefix h (ss.filter fun t ↦ decide (t < s)) (wall ξ s)
  have he (s : ℚ) : coeff M (V s * F) = coeff M (wall ξ s) * coeff 0 F := by
    have e := coeff_mul_difference hm (wallPrefix_zero_jet h
      (ss.filter fun t ↦ decide (t < s)) (hw s)) (P := F) (Q := F)
      (fun _ _ ↦ rfl) (map_zero _)
    simpa only [zero_mul, map_zero, sub_zero, wallPrefix_top h _ hm (hw s)] using e
  have ec : coeff M (wallVariation h ξ ss * F) =
      ∑ s ∈ ss.toFinset, coeff M (wall ξ s) * coeff 0 F := by
    change coeff M ((∑ s ∈ ss.toFinset, V s) * F) = _
    rw [Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ he s
  let G (s : ℚ) (x : ℝ) := coeff M (wall ξ s) (x : ℂ) * coeff 0 F (x : ℂ)
  have hi (s : ℚ) : Continuous (G s) :=
    (((entire_wall ξ s).continuous M).mul (thetaPiece_mem_iff.mp hf).1.continuous).comp
      Complex.continuous_ofReal
  rw [transverseCT, ec, ← sum_wall_top_integral ξ hm hs]
  simp only [Finset.sum_apply, Pi.mul_apply]
  rw [intervalIntegral.integral_finsetSum (f := G) (fun s _ ↦ (hi s).intervalIntegrable 0 1)]
  exact List.sum_toFinset (fun s ↦ ∫ x in (0 : ℝ)..1, G s x) hs.1.nodup

end FormalNeighborhoods
