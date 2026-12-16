module

public import FormalNeighborhoods.Formal.Family.Deck
public import FormalNeighborhoods.Theta.Analytic
import TauCeti.Analysis.Analytic.Constructions

/-!
# Analytic wall families and their finite charts

The standard wall actions and their chart coefficients depend jointly analytically on a family of wall rows. The periodic deck discrepancy admits a wall component and a jointly analytic correction.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries Filter MeasureTheory WallConstantTerm
open scoped Topology
attribute [local fun_prop] analyticAt_fst analyticAt_snd

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

section PositivePeriod
variable {n : ℕ} (hn : 0 < n) {τ : P → ℂ} (ht : ∀ t, 0 < (τ t).im)

theorem JointAnalyticAt.wall {p : P} (hτ : AnalyticAt ℂ τ p)
    {h : P → (m : ℕ) → Fin (n*m) → ℂ}
    (hh : ∀ m j, AnalyticAt ℂ (fun t ↦ h t m j) p) (s : ℚ) :
    JointAnalyticAt (fun t ↦ wall (d := ⟨n,hn,τ t,ht t⟩) (h t) s) p := by
  intro j z
  let l : ℤ := ⌊s * j⌋
  change AnalyticAt ℂ (fun q : P × ℂ ↦ coeff j (FormalNeighborhoods.wall
    (d := ⟨n,hn,τ q.1,ht q.1⟩) (h q.1) s) q.2) (p,z)
  have htau : AnalyticAt ℂ (fun q : P × ℂ ↦ τ q.1) (p,z) :=
    hτ.comp_of_eq analyticAt_fst rfl
  by_cases hj : 0 < j ∧ (l : ℚ) = s * j
  · have hi : (l % ((n*j : ℕ) : ℤ)).toNat < n*j := by
      have hN : 0 < ((n*j : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hn hj.1
      have h0 := Int.emod_nonneg l hN.ne'
      exact_mod_cast (Int.toNat_lt h0).mpr (Int.emod_lt_of_pos l hN)
    let i : Fin (n*j) := ⟨_,hi⟩
    have hc : AnalyticAt ℂ (fun q : P × ℂ ↦ h q.1 j i) (p,z) :=
      (hh j i).comp_of_eq analyticAt_fst rfl
    have he : AnalyticAt ℂ (fun q : P × ℂ ↦
        Complex.exp (-kappa * (τ q.1 * (l : ℂ)^2 / (2*n*j) + l*q.2))) (p,z) := by fun_prop
    exact (hc.mul he).congr (Eventually.of_forall fun q ↦ by
      simp only [Pi.mul_apply, FormalNeighborhoods.wall, coeff_mk, l, ite_eq_left hj, Walls.entry,
        dite_eq_left hi]
      rfl)
  · simpa only [FormalNeighborhoods.wall, coeff_mk, l, ite_eq_right hj] using
      (analyticAt_const (v := (0 : ℂ)) (x := (p,z)))

theorem JointAnalyticAt.poleStandardStep {p : P} (hτ : AnalyticAt ℂ τ p)
    {h : P → (m : ℕ) → Fin (n*m) → ℂ}
    (hh : ∀ m j, AnalyticAt ℂ (fun t ↦ h t m j) p)
    {F : P → Series} (hF : JointAnalyticAt F p) (a : ℕ) (ss : List ℚ) :
    JointAnalyticAt (fun t ↦ poleStandardStep (d := ⟨n,hn,τ t,ht t⟩) (h t) ss a (F t)) p := by
  induction ss with
  | nil =>
    intro j z
    let f (q : P × ℂ) := TauCeti.thetaFactor n (τ q.1) 0 0 0 1 q.2
    have htau : AnalyticAt ℂ (fun q : P × ℂ ↦ τ q.1) (p,z) :=
      hτ.comp_of_eq analyticAt_fst rfl
    have hf : AnalyticAt ℂ f (p,z) := by unfold f; simp only [TauCeti.thetaFactor_def]; fun_prop
    have hshift : AnalyticAt ℂ (fun q : P × ℂ ↦ (q.1,q.2+τ q.1)) (p,z) :=
      analyticAt_fst.prod (analyticAt_snd.add htau)
    have hc : AnalyticAt ℂ (fun q : P × ℂ ↦ coeff j (F q.1) (q.2+τ q.1)) (p,z) :=
      (hF j (z+τ p)).comp_of_eq hshift rfl
    change AnalyticAt ℂ (fun q : P × ℂ ↦ coeff j
      (deckNumerator ⟨n,hn,τ q.1,ht q.1⟩ a (F q.1)) q.2) (p,z)
    simp only [deckNumerator, coeff_mk]
    exact ((hf.pow j).mul ((hf.inv (TauCeti.thetaFactor_ne_zero _ _ _)).pow a)).mul hc
  | cons s ss ih =>
    simp only [poleStandardStep_cons]
    exact (JointAnalyticAt.wall hn ht hτ hh s).poleFlow ih a

/-- The standard chart coefficients are jointly analytic in the base and parameter for an analytic
family of periods and wall rows. -/
theorem JointAnalyticAt.standardChart {p : P} (hτ : AnalyticAt ℂ τ p)
    {h : P → (m : ℕ) → Fin (n*m) → ℂ}
    (hh : ∀ m j, AnalyticAt ℂ (fun t ↦ h t m j) p) (μ : ℝ) :
    JointAnalyticAt (fun t ↦ (standardChart (d := ⟨n,hn,τ t,ht t⟩) (h t) μ).Z) p ∧
      JointAnalyticAt (fun t ↦ (standardChart (d := ⟨n,hn,τ t,ht t⟩) (h t) μ).R) p := by
  have hsl {m : ℕ} {ss : List ℚ} (hs : IsSlopeList (⟨n,hn,τ p,ht p⟩ : Data) μ m ss) (t : P) :
      IsSlopeList (⟨n,hn,τ t,ht t⟩ : Data) μ m ss := hs
  constructor
  · intro j z
    obtain ⟨ss,hs⟩ := exists_isSlopeList (⟨n,hn,τ p,ht p⟩ : Data) μ j
    have he (t : P) := (standardChart_agree (h t) (hsl hs t)).1 j (Nat.lt_succ_self j)
    simp only [he]
    exact (JointAnalyticAt.poleStandardStep hn ht hτ hh (.base p) 0 ss) j z
  · intro j z
    obtain ⟨ss,hs⟩ := exists_isSlopeList (⟨n,hn,τ p,ht p⟩ : Data) μ (j+1)
    have he (t : P) := (standardChart_agree (h t) (hsl hs t)).2 j (by omega)
    simp only [he]
    exact ((JointAnalyticAt.poleStandardStep hn ht hτ hh (.X p) 0 ss).tail) j z

variable [FiniteDimensional ℂ P]

theorem wall_degree_split_family {m : ℕ} (hm : 0 < m) {U : Set P} (hu : IsOpen U)
    (hτ : AnalyticOnNhd ℂ τ U) (μ : ℝ) {ss : List ℚ}
    (hs : ∀ t, IsSlopeList (⟨n,hn,τ t,ht t⟩ : Data) μ m ss) {R : P → ℂ → ℂ}
    (eR : AnalyticOnNhd ℂ (fun q : P × ℂ ↦ R q.1 q.2) (U ×ˢ Set.univ))
    (pR : ∀ t ∈ U, Function.Periodic (R t) 1) :
    ∃ (r : P → Fin (n*m) → ℂ) (K : P → ℂ → ℂ),
      (∀ j, AnalyticOnNhd ℂ (fun t ↦ r t j) U) ∧
      AnalyticOnNhd ℂ (fun q : P × ℂ ↦ K q.1 q.2) (U ×ˢ Set.univ) ∧
      ∀ t ∈ U, Differentiable ℂ (K t) ∧ Function.Periodic (K t) 1 ∧
        ∀ z, R t z + K t z - Data.factor ⟨n,hn,τ t,ht t⟩ (0,1) z ^ m * K t (z+τ t) =
          wallDegree (d := ⟨n,hn,τ t,ht t⟩) (Pi.single m (r t)) m ss z := by
  let d (t : P) : Data := ⟨n,hn,τ t,ht t⟩
  let θ (t : P) (j : Fin (n*m)) := TauCeti.thetaSectionsBasis (Nat.mul_pos hn hm) (ht t) 0 0 j
  let r (t : P) (j : Fin (n*m)) :=
    (∫ x : ℝ in 0..1, R t (x : ℂ) * (θ t j).val x) * wallGaussian (d t) m j
  have hr (j : Fin (n*m)) : AnalyticOnNhd ℂ (fun t ↦ r t j) U := by
    intro t hp
    have hθ (z : ℂ) : AnalyticAt ℂ (fun q : P × ℂ ↦ (θ q.1 j).val q.2) (t,z) := by
      have ha := analyticAt_characteristicTheta (n*m) (Nat.mul_pos hn hm) j (ht t) (z := z)
      have htau : AnalyticAt ℂ (fun q : P × ℂ ↦ τ q.1) (t,z) :=
        (hτ t hp).comp_of_eq analyticAt_fst rfl
      have hcomp := ha.comp_of_eq (htau.prod analyticAt_snd) rfl
      exact hcomp.congr (Eventually.of_forall fun q ↦ by simp [θ])
    have hg : AnalyticAt ℂ (fun t ↦ wallGaussian (d t) m j) t := by
      have hh := hτ t hp
      change AnalyticAt ℂ (fun t ↦ Complex.exp (kappa * τ t * (j.val : ℂ)^2 / (2*n*m))) t
      fun_prop
    exact (analyticAt_period_integral (fun z ↦ (eR (t,z) ⟨hp,Set.mem_univ _⟩).mul (hθ z))).mul hg
  let W (t : P) := wallDegree (d := d t) (Pi.single m (r t)) m ss
  have eW : AnalyticOnNhd ℂ (fun q : P × ℂ ↦ W q.1 q.2) (U ×ˢ Set.univ) := by
    intro q hq
    have hsingle (j : ℕ) (i : Fin (n*j)) :
        AnalyticAt ℂ (fun t ↦ (Pi.single m (r t) : Walls (d t)) j i) q.1 := by
      by_cases hj : j = m
      · subst j
        simpa only [Pi.single_eq_same] using hr i q.1 hq.1
      · simp only [Pi.single_eq_of_ne hj, Pi.zero_apply]
        exact analyticAt_const
    have hsum (sl : List ℚ) : AnalyticAt ℂ (fun q : P × ℂ ↦
        wallDegree (d := d q.1) (Pi.single m (r q.1)) m sl q.2) q := by
      induction sl with
      | nil => exact analyticAt_const
      | cons s sl ih =>
        change AnalyticAt ℂ (fun q : P × ℂ ↦ coeff m (wall (d := d q.1) (Pi.single m (r q.1)) s) q.2 +
          wallDegree (d := d q.1) (Pi.single m (r q.1)) m sl q.2) q
        exact (JointAnalyticAt.wall hn ht (hτ q.1 hq.1) hsingle s m q.2).add ih
    exact hsum ss
  have eRt (t : P) (hp : t ∈ U) : Differentiable ℂ (R t) := fun z ↦
    ((eR (t,z) ⟨hp,Set.mem_univ _⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
  have hOrth (t : P) (hp : t ∈ U) (f : ThetaPiece (d t) m) :
      (∫ x : ℝ in 0..1, (W t - R t) x * f.val x) = 0 := by
    have eWt := wallDegree_differentiable (d := d t) (Pi.single m (r t)) m ss
    simp only [Pi.sub_apply, sub_mul]
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_theta_mul (W t) eWt.continuous f)
      (intervalIntegrable_theta_mul _ (eRt t hp).continuous f), sub_eq_zero]
    unfold W
    rw [wallDegree_pairing _ hm (hs t)]
    let ℓ := periodFunctional (d := d t) (m := m) (R t) (eRt t hp).continuous
    change wallValue (Pi.single m (r t)) m f = ℓ f
    have hEq : wallValue (Pi.single m (r t)) m = ℓ := by
      apply (TauCeti.thetaSectionsBasis (Nat.mul_pos hn hm) (ht t) 0 0).ext
      intro i
      rw [wallValue_single hm]
      change (∫ x : ℝ in 0..1, R t (x : ℂ) * (θ t i).val x) * wallGaussian (d t) m i /
        wallGaussian (d t) m i = _
      have hNZ : wallGaussian (d t) m i ≠ 0 := Complex.exp_ne_zero _
      rw [mul_div_cancel_right₀ _ hNZ]
      rfl
    rw [hEq]
  have eS : AnalyticOnNhd ℂ (fun q : P × ℂ ↦ (W q.1 - R q.1) q.2) (U ×ˢ Set.univ) :=
    fun q hq ↦ (eW q hq).sub (eR q hq)
  obtain ⟨K,eK,hK⟩ := negativeDeck_family hn hm hu hτ (fun t _ ↦ ht t) eS
    (fun t hp ↦ (wallDegree_periodic _ _ _).sub (pR t hp)) hOrth
  refine ⟨r,K,hr,eK,fun t hp ↦ ⟨(hK t hp).1,(hK t hp).2.1,fun z ↦ ?_⟩⟩
  have he := (hK t hp).2.2 z
  change K t z - Data.factor (d t) (0,1) z ^ m * K t (z+τ t) = W t z - R t z at he
  change R t z + K t z - Data.factor (d t) (0,1) z ^ m * K t (z+τ t) = W t z
  linear_combination he

end PositivePeriod
end FormalNeighborhoods
