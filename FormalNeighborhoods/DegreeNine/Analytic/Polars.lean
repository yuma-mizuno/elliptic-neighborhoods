module

public import FormalNeighborhoods.DegreeNine.Analytic.Difference
import FormalNeighborhoods.Formal.Family.Algebra

/-!
# Holomorphic families of polar numerators

Prescribed theta leading sections admit locally holomorphic choices of
truncated polar numerators. These families supply the analytic inputs to the
obstruction equations for the next wall row.
-/

public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods LaurentDifference PowerSeries Function

private theorem joint_replace_coeff {U : ℂ → Series} {G : ℂ → ℂ → ℂ} {τ : ℂ}
    (hU : JointAnalyticAt U τ) (hG : ∀ z, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ G p.1 p.2) (τ,z))
    (M : ℕ) :
    JointAnalyticAt (fun t ↦ PowerSeries.mk fun j ↦ if j = M then G t else coeff j (U t)) τ := by
  intro j z
  simp only [coeff_mk]
  by_cases hj : j = M
  · simpa only [ite_eq_left hj] using hG z
  · simpa only [ite_eq_right hj] using hU j z

private theorem defect_regular (t : ℂ) (ht : 0 < t.im) (w : Walls) (a M : ℕ)
    {U : Series} (eU : Entire U) (pU : PeriodicSeries U) :
    Differentiable ℂ (coeff M (step t w a M U - U)) ∧
      Periodic (coeff M (step t w a M U - U)) 1 := by
  have hstep := step_eq t ht w a M U
  rw [hstep]
  let V := poleStandardStep (d := data t ht) w (slopes M) a U
  have hV : Entire V := Entire.poleStandardStep (d := data t ht) eU w (slopes M) a
  have hpV : PeriodicSeries V := PeriodicSeries.poleStandardStep (d := data t ht) pU w (slopes M) a
  have heDiff : Entire (V - U) := hV.sub eU
  have hpDiff : PeriodicSeries (V - U) := hpV.sub pU
  exact ⟨fun z ↦ (heDiff M z).differentiableAt, hpDiff M⟩

private theorem joint_correction {S : Set ℂ} (hS : IsOpen S) (hUpper : ∀ t ∈ S, 0 < t.im)
    (b : ℕ) {R : ℂ → ℂ → ℂ}
    (hR : ∀ t ∈ S, ∀ z, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ R p.1 p.2) (t,z))
    (hEntire : ∀ t ∈ S, Differentiable ℂ (R t) ∧ Periodic (R t) 1)
    (hMean : b = 0 → ∀ t ∈ S, (∫ x : ℝ in 0..1, R t (x : ℂ)) = 0) :
    ∃ G : ℂ → ℂ → ℂ,
      (∀ t ∈ S, ∀ z, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ G p.1 p.2) (t,z)) ∧
      ∀ t (ht : t ∈ S), Differentiable ℂ (G t) ∧ Periodic (G t) 1 ∧ ∀ z,
        G t z - ((data t (hUpper t ht)).factor (0, 1) z)⁻¹ ^ b * G t (z+t) = R t z := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine ⟨fun t z ↦ laurentSum (zeroLaurentCoeff t (periodicLaurentCoeff (R t)))
      (Complex.exp (kappa*z)), ?_, fun t ht ↦ ?_⟩
    · intro t ht z
      exact zeroDeck_family_analyticAt hS hUpper hR hEntire ht
    · simpa only [pow_zero, one_mul] using
        zeroDeck_series_spec (data t (hUpper t ht)) (hEntire t ht).1 (hEntire t ht).2 (hMean rfl t ht)
  · let : NeZero (9*b) := ⟨(by omega : 9*b ≠ 0)⟩
    refine ⟨fun t z ↦ laurentSum (positiveLaurentCoeff 9 b t
      (periodicLaurentCoeff (R t))) (Complex.exp (kappa*z)), ?_, fun t ht ↦ ?_⟩
    · intro t ht z
      exact positiveDeck_family_analyticAt b hb hS hUpper hR hEntire ht
    · exact positiveDeck_series_spec (data t (hUpper t ht)) hb (hEntire t ht).1 (hEntire t ht).2

private theorem analytic_prefix_extend {S : Set ℂ} (hS : IsOpen S) (hUpper : ∀ t ∈ S, 0 < t.im)
    {w : ℂ → Walls} (hw : ∀ t ∈ S, ∀ j k, AnalyticAt ℂ (fun u ↦ w u j k) t)
    (a M : ℕ) (hM : M+1 ≤ a) {U : ℂ → Series}
    (hU : ∀ t ∈ S, JointAnalyticAt U t)
    (hInv : ∀ t (ht : t ∈ S), polePrefix (d := data t (hUpper t ht)) (w t) slopeCut a M (U t)) :
    ∃ V : ℂ → Series, (∀ t ∈ S, JointAnalyticAt V t) ∧ ∀ t (ht : t ∈ S),
      polePrefix (d := data t (hUpper t ht)) (w t) slopeCut a (M+1) (V t) ∧
        EqBelow (M+1) (V t) (U t) := by
  let R (t z : ℂ) := coeff (M+1) (step t (w t) a (M+1) (U t) - U t) z
  have hR (t : ℂ) (ht : t ∈ S) (z : ℂ) :
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ R p.1 p.2) (t,z) :=
    ((jointAnalyticAt_step (hU t ht) (hw t ht) a (M+1)).sub (hU t ht)) (M+1) z
  have hEntire (t : ℂ) (ht : t ∈ S) : Differentiable ℂ (R t) ∧ Periodic (R t) 1 :=
    defect_regular t (hUpper t ht) (w t) a (M+1) (hInv t ht).1 (hInv t ht).2.1
  have hMean (he : a-(M+1) = 0) (t : ℂ) (ht : t ∈ S) : (∫ x : ℝ in 0..1, R t (x : ℂ)) = 0 := by
    have heq : a = M+1 := by omega
    unfold R
    rw [step_eq t (hUpper t ht), ← heq]
    exact poleTopMean_zero (d := data t (hUpper t ht)) (w t) (slopes a) a
      (U := U t) (hInv t ht).1 (hInv t ht).2.1
  obtain ⟨G, hGa, hGe⟩ := joint_correction (R := R) hS hUpper (a-(M+1)) hR hEntire hMean
  refine ⟨fun t ↦ PowerSeries.mk fun j ↦ if j = M+1 then G t else coeff j (U t),
    fun t ht ↦ joint_replace_coeff (hU t ht) (hGa t ht) (M+1), fun t ht ↦ ?_⟩
  obtain ⟨hGt, hGp, hGstep⟩ := hGe t ht
  have hGstep' (z : ℂ) : G t z - ((data t (hUpper t ht)).factor (0, 1) z)⁻¹ ^ (a-(M+1)) *
      G t (z+t) = coeff (M+1)
        (poleStandardStep (d := data t (hUpper t ht)) (w t) (slopes (M+1)) a (U t) - U t) z := by
    simpa only [R, step_eq t (hUpper t ht)] using hGstep z
  exact polePrefix_extend_of_solution (d := data t (hUpper t ht)) (w t) slopeCut a M hM
    (slopes_spec t (hUpper t ht) (M+1)) (hInv t ht) hGt hGp hGstep'

/-- Choose polynomial polar representatives with coefficients jointly analytic in
the parameter and base point. The normalization is the explicit Fourier solution
in each step of the triangular difference equation. -/
theorem exists_analytic_polars (S : Set ℂ) (hS : IsOpen S) (hUpper : ∀ t ∈ S, 0 < t.im)
    {w : ℂ → Walls} (hw : ∀ t ∈ S, ∀ j k, AnalyticAt ℂ (fun u ↦ w u j k) t)
    (a : ℕ) {f : ℂ → ℂ → ℂ}
    (hf : ∀ t ∈ S, ∀ z, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ f p.1 p.2) (t,z))
    (hTheta : ∀ t ∈ S, f t ∈ Sections t a) :
    ∃ U : ℂ → Series, (∀ t ∈ S, JointAnalyticAt U t) ∧
      ∀ t (ht : t ∈ S), IsPolarRepresentative t (w t) a ⟨f t, hTheta t ht⟩ (U t) := by
  have hPrefix (M : ℕ) (hM : M ≤ a) : ∃ U : ℂ → Series,
      (∀ t ∈ S, JointAnalyticAt U t) ∧ ∀ t (ht : t ∈ S),
        polePrefix (d := data t (hUpper t ht)) (w t) slopeCut a M (U t) ∧ coeff 0 (U t) = f t := by
    induction M with
    | zero =>
      refine ⟨fun t ↦ C (f t), fun t ht ↦ JointAnalyticAt.C (hf t ht), fun t ht ↦ ?_⟩
      exact ⟨polePrefix_zero (d := data t (hUpper t ht)) (w t) slopeCut a ⟨f t, hTheta t ht⟩,
        coeff_zero_C _⟩
    | succ M ih =>
      obtain ⟨U, hU, hInv⟩ := ih (by omega)
      obtain ⟨V, hV, hVt⟩ :=
        analytic_prefix_extend hS hUpper hw a M hM hU (fun t ht ↦ (hInv t ht).1)
      exact ⟨V, hV, fun t ht ↦ ⟨(hVt t ht).1,
        (PowerSeries.jet_eq_jet_iff.mp (hVt t ht).2 0 (by omega)).trans (hInv t ht).2⟩⟩
  obtain ⟨U, hU, hP⟩ := hPrefix a le_rfl
  exact ⟨U, hU, fun t ht ↦ (isPolarRepresentative_iff t (hUpper t ht) (w t) a _ _).mpr (hP t ht)⟩

end DegreeNine
