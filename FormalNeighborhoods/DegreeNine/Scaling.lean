module

public import FormalNeighborhoods.DegreeNine.Reconstruction

/-!
# Scaling the normal coordinate

Substitution of `cv` for `v` multiplies each height-`m` wall by `c^m` and
commutes with the wall action on pole numerators.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open PowerSeries

/-- Multiply the height-`m` wall by `c^m`. -/
def scaleWalls (c : ℂ) (w : Walls) : Walls := fun m j ↦ c ^ m * w m j

/-- Substitute `cv` for the formal normal variable `v`. -/
abbrev scaleSeries (c : ℂ) : Series →+* Series := PowerSeries.rescale (fun _ ↦ c)

theorem coeff_scaleSeries_apply (c : ℂ) (U : Series) (j : ℕ) (z : ℂ) :
    coeff j (scaleSeries c U) z = c ^ j * coeff j U z := by
  simp only [coeff_rescale, Pi.mul_apply, Pi.pow_apply]

private theorem atIndex_scaleWalls (c : ℂ) (w : Walls) (j : ℕ) (p : ℤ) :
    atIndex (scaleWalls c w j) p = c ^ j * atIndex (w j) p := by
  by_cases hn : 9 * j = 0 <;> simp [atIndex, hn, scaleWalls]

theorem wall_scale (τ c : ℂ) (w : Walls) (s : ℚ) :
    wall τ (scaleWalls c w) s = scaleSeries c (wall τ w s) := by
  ext j : 1
  funext z
  unfold wall
  simp only [coeff_scaleSeries_apply, coeff_mk]
  split <;> simp only [atIndex_scaleWalls, mul_assoc, mul_zero]

private theorem D_scale (c : ℂ) (U : Series) :
    D (scaleSeries c U) = scaleSeries c (D U) := by
  ext j : 1
  funext z
  simp only [D, coeff_mk, coeff_scaleSeries_apply]
  rw [show coeff j (scaleSeries c U) = fun v ↦ c ^ j * coeff j U v from
    funext (coeff_scaleSeries_apply c U j)]
  rw [deriv_const_mul_field, mul_div_assoc]

private theorem coeff_E (U : Series) (j : ℕ) : coeff j (E U) = (j : ℂ → ℂ) * coeff j U := by
  cases j with
  | zero => simp [E, coeff_zero_X_mul]
  | succ j => rw [E, coeff_succ_X_mul, coeff_derivative, mul_comm, Nat.cast_succ]

private theorem E_scale (c : ℂ) (U : Series) :
    E (scaleSeries c U) = scaleSeries c (E U) := by
  ext j : 1
  rw [coeff_rescale, coeff_E, coeff_rescale, coeff_E]
  ac_rfl

theorem flow_scale (c : ℂ) (a : ℕ) (H U : Series) :
    flow a (scaleSeries c H) (scaleSeries c U) = scaleSeries c (flow a H U) := by
  let ad (K P : Series) := E K * D P - D K * (E P - a • P)
  have hcomm : Function.Semiconj (scaleSeries c) (ad H) (ad (scaleSeries c H)) := by
    intro P
    simp only [ad, map_sub, map_mul, map_nsmul, D_scale, E_scale]
  ext j : 1
  change coeff j (PowerSeries.mk (fun d ↦ ∑ i ∈ Finset.range (d+1),
      coeff i (PowerSeries.exp ℚ) • coeff d ((ad (scaleSeries c H))^[i] (scaleSeries c U)))) =
    coeff j (scaleSeries c (PowerSeries.mk (fun d ↦ ∑ i ∈ Finset.range (d+1),
      coeff i (PowerSeries.exp ℚ) • coeff d ((ad H)^[i] U))))
  simp only [coeff_rescale, coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hcomm.iterate_right i U, coeff_rescale, mul_smul_comm]

theorem step_scale (τ c : ℂ) (w : Walls) (a M : ℕ) (U : Series) :
    step τ (scaleWalls c w) a M (scaleSeries c U) = scaleSeries c (step τ w a M U) := by
  let deck (P : Series) := PowerSeries.mk fun j z ↦
    let t := TauCeti.thetaFactor 9 τ 0 0 0 1 z
    t ^ j * t⁻¹ ^ a * coeff j P (z + τ)
  have hdeck : deck (scaleSeries c U) = scaleSeries c (deck U) := by
    ext j : 1
    funext z
    simp only [deck, coeff_scaleSeries_apply, coeff_mk]
    ac_rfl
  change (slopes M).foldr _ (deck (scaleSeries c U)) = scaleSeries c ((slopes M).foldr _ (deck U))
  rw [hdeck]
  exact List.foldr_hom (scaleSeries c) fun s P ↦ by
    rw [wall_scale, flow_scale]

/-- Existence of polar lifts is preserved by rescaling the formal normal coordinate. -/
theorem lifts_scale {τ c : ℂ} {w : Walls} (lift : Lifts τ w) : Lifts τ (scaleWalls c w) := by
  intro a ha f
  obtain ⟨U, hU, h₀⟩ := lift a ha f
  refine ⟨scaleSeries c U, ⟨?_, ?_⟩, ?_⟩
  · intro j
    have hcoeff : coeff j (scaleSeries c U) = fun z ↦ c ^ j * coeff j U z :=
      funext (coeff_scaleSeries_apply c U j)
    rw [hcoeff]
    exact ⟨(hU.1 j).1.const_mul _, fun z ↦ congrArg (fun x ↦ c ^ j * x) ((hU.1 j).2 z)⟩
  · intro M
    have horig := (PowerSeries.jet_eq_jet_iff.mp (hU.2 M))
    apply PowerSeries.jet_eq_jet_iff.mpr
    intro j hj
    rw [step_scale, coeff_rescale, coeff_rescale, horig j hj]
  · rw [coeff_rescale, pow_zero, one_mul, h₀]

theorem compare_original_of_brackets_span_lifts_iff_plane_cubic
    {τ : ℂ} {hτ : 0 < τ.im} (span : BracketsSpan τ) (criterion : LiftsIff τ hτ)
    (cubic : PlaneCubic τ hτ) (h : Walls)
    (initial : ∀ j, ModularForm.eta τ ^ 3 * h 1 j = seed j) (lift : Lifts τ h) :
    ∀ m j, ModularForm.eta τ ^ (3*m) * h m j = walls τ m j := by
  let w := scaleWalls (ModularForm.eta τ ^ 3) h
  have hw : Solves τ hτ w :=
    ⟨funext (by simpa [w, scaleWalls] using initial), (criterion w).mp (lifts_scale lift)⟩
  have hwalls := (reconstruction_of_brackets_span_lifts_iff_plane_cubic span criterion cubic).1
  have heq := solves_eq_of_brackets_span span hw hwalls
  intro m j
  rw [← heq, pow_mul]
  rfl

end DegreeNine
