module

public import FormalNeighborhoods.Polar.Defs
public import FormalNeighborhoods.Formal.Wall.ConstantTerm
public import FormalNeighborhoods.Polar.Slope.Basic

/-!
# Coefficients and jets of the polar wall action

The action on a finite jet depends only on the wall rows and slopes that contribute to that jet. The leading coefficient of an invariant polar representative is a theta section.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

variable {d : Data}

theorem coeff_wall_zero (h : Walls d) (s : ℚ) : coeff 0 (wall h s) = 0 := by
  funext z
  simp [wall]

theorem wall_agree {h k : Walls d} {m : ℕ} (hprev : ∀ j < m, h j = k j) (s : ℚ) :
    AgreeBelow m (wall h s) (wall k s) := by
  intro j hj
  funext z
  simp only [wall, coeff_mk, Walls.entry, hprev j hj]

/-- The complex derivative in the affine coordinate divided by `2πi`, as used in the polar
Hamiltonian derivation. -/
def poleDerivative (f : ℂ → ℂ) (z : ℂ) : ℂ := deriv f z / kappa

theorem poleDerivative_zero : poleDerivative 0 = 0 := by
  funext z
  simp [poleDerivative]

/-- The second deck translation on a pole numerator, including the normal multiplier appropriate
to its pole bound. -/
abbrev deckNumerator (d : Data) (a : ℕ) (F : Series) : Series :=
  PowerSeries.mk fun j z ↦
    d.factor (0, 1) z ^ j * (d.factor (0, 1) z)⁻¹ ^ a * coeff j F (z + d.τ)

theorem coeff_poleStandardStep_zero (h : Walls d) (ss : List ℚ) (a : ℕ) (F : Series) (z : ℂ) :
    coeff 0 (poleStandardStep h ss a F) z = (d.factor (0, 1) z)⁻¹ ^ a * coeff 0 F (z + d.τ) := by
  have he := congrFun (foldr_coeff_zero poleDerivative a (deckNumerator d a F) (ss.map (wall h))) z
  simp only [List.foldr_map] at he
  exact he.trans (by simp)

theorem poleStandardStep_cons (h : Walls d) (s : ℚ) (ss : List ℚ) (a : ℕ) (F : Series) :
    poleStandardStep h (s :: ss) a F = poleFlow a (wall h s) (poleStandardStep h ss a F) := rfl

theorem poleStandardStep_agree {h k : Walls d} {m : ℕ} (hprev : ∀ j < m, h j = k j)
    (ss : List ℚ) (a : ℕ) (F : Series) :
    AgreeBelow m (poleStandardStep h ss a F) (poleStandardStep k ss a F) := by
  exact foldr_flow_agree poleDerivative a m (V := deckNumerator d a F) (fun _ _ ↦ rfl) (wall h) (wall k)
    (wall_agree hprev) ss

theorem poleStandardStep_input_agree (h : Walls d) (ss : List ℚ) (a M : ℕ) {F G : Series}
    (hFG : AgreeBelow M F G) : AgreeBelow M (poleStandardStep h ss a F) (poleStandardStep h ss a G) := by
  have hD : AgreeBelow M (deckNumerator d a F) (deckNumerator d a G) := by
    intro j hj
    simp only [coeff_mk, hFG j hj]
  exact foldr_flow_agree poleDerivative a M hD (wall h) (wall h) (fun _ _ _ ↦ rfl) ss

theorem wall_agree_zero_of_not_hitsDegree {M : ℕ} (h : Walls d) (s : ℚ)
    (hs : ¬ HitsDegree M s) : AgreeBelow (M + 1) (wall h s) 0 := by
  intro j hj
  rw [map_zero]
  funext z
  have he : ¬ (0 < j ∧ (⌊s * j⌋ : ℚ) = s * j) := by
    rintro ⟨hj₀, hp⟩
    exact hs ⟨j, hj₀, Nat.lt_succ_iff.mp hj, _, hp.symm⟩
  simp [wall, he]

theorem poleStandardStep_filter_hitsDegree (h : Walls d) (a M : ℕ) (F : Series) (ss : List ℚ) :
    letI := Classical.decPred (HitsDegree M)
    AgreeBelow (M + 1) (poleStandardStep h ss a F)
      (poleStandardStep h (ss.filter fun s ↦ decide (HitsDegree M s)) a F) := by
  classical
  induction ss with
  | nil => intro j hj; rfl
  | cons s ss ih =>
    by_cases hs : HitsDegree M s
    · simp only [List.filter_cons, hs, decide_true, ite_true, poleStandardStep_cons]
      exact AgreeBelow.flow (D := poleDerivative) (a := a) (fun _ _ ↦ rfl) ih
    · simp only [List.filter_cons, hs, decide_false, Bool.false_eq_true, ite_false, poleStandardStep_cons]
      have he := (wall_agree_zero_of_not_hitsDegree h s hs).flow (D := poleDerivative) (a := a) ih
      rw [zero_flow poleDerivative poleDerivative_zero] at he
      exact he

theorem poleStandardStep_agree_of_le (h : Walls d) {μ : ℝ} {M N : ℕ} {ss tt : List ℚ}
    (hs : IsSlopeList d μ M ss) (ht : IsSlopeList d μ N tt) (hNM : N ≤ M) (a : ℕ) (F : Series) :
    AgreeBelow (N + 1) (poleStandardStep h ss a F) (poleStandardStep h tt a F) := by
  classical
  have hFilter := (hs.filter_hitsDegree hNM).eq ht
  exact hFilter ▸ poleStandardStep_filter_hitsDegree h a N F ss

theorem IsPolarClass.of_agree {h k : Walls d} {μ : ℝ} {a : ℕ} {F : Series}
    (hF : IsPolarClass h μ a F) (hprev : ∀ j ≤ a, h j = k j) : IsPolarClass k μ a F := by
  refine ⟨hF.1, hF.2.1, hF.2.2.1, fun ss hss ↦ ?_⟩
  have h := poleStandardStep_agree (m := a + 1) (fun j hj ↦ hprev j (by omega)) ss a F
  exact (PowerSeries.jet_eq_jet_iff.mpr h).symm.trans (hF.2.2.2 ss hss)

theorem IsPolarClass.deckNumerator_zero {h : Walls d} {μ : ℝ} {a : ℕ} {F : Series}
    (hF : IsPolarClass h μ a F) : coeff 0 (deckNumerator d a F) = coeff 0 F := by
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ (a + 0)
  have he := PowerSeries.jet_eq_jet_iff.mp (hF.2.2.2 ss hs) 0 (by omega)
  funext z
  have hz := congrFun he z
  rw [coeff_poleStandardStep_zero] at hz
  exact (by simp : coeff 0 (deckNumerator d a F) z = _).trans hz

theorem leading_of_deckNumerator_zero {a : ℕ} {F : Series} (hF : Entire F)
    (hP : PeriodicSeries F) (hD : coeff 0 (deckNumerator d a F) = coeff 0 F) :
    coeff 0 F ∈ ThetaPiece d a := by
  refine TauCeti.mem_thetaSections_iff.mpr ⟨fun z ↦ (hF 0 z).differentiableAt, ?_, ?_⟩
  · intro z
    simpa using hP 0 z
  · intro z
    have hJ := congrFun hD z
    simp only [coeff_mk, pow_zero, one_mul] at hJ
    have hFactor : d.factor (0, 1) z ^ a * (d.factor (0, 1) z)⁻¹ ^ a = 1 := by
      have hn : d.factor (0, 1) z ≠ 0 := TauCeti.thetaFactor_ne_zero 0 1 z
      rw [← mul_pow, mul_inv_cancel₀ hn, one_pow]
    have hShift := congrArg (fun x ↦ d.factor (0, 1) z ^ a * x) hJ
    simp only [← mul_assoc, hFactor, one_mul] at hShift
    rw [hShift, Data.factor, TauCeti.thetaFactor_zero_one, ← Complex.exp_natCast_mul]
    congr 2
    push_cast
    ring

/-- The leading coefficient of an invariant polar representative belongs to the theta piece of its
pole order. -/
theorem IsPolarClass.leading {h : Walls d} {μ : ℝ} {a : ℕ} {F : Series}
    (hF : IsPolarClass h μ a F) : coeff 0 F ∈ ThetaPiece d a :=
  leading_of_deckNumerator_zero hF.1 hF.2.1 hF.deckNumerator_zero

theorem poleStandardStep_top_difference {h k : Walls d} {m : ℕ} (hm : 0 < m)
    (hprev : ∀ j < m, h j = k j) (ss : List ℚ) (a : ℕ) (F : Series) (z : ℂ)
    {f : ℂ → ℂ} (hf : coeff 0 (deckNumerator d a F) = f) :
    coeff m (poleStandardStep h ss a F) z - coeff m (poleStandardStep k ss a F) z =
      (ss.map fun s ↦
        (m : ℂ) * (coeff m (wall h s) z - coeff m (wall k s) z) * poleDerivative f z +
          (poleDerivative (coeff m (wall h s)) z - poleDerivative (coeff m (wall k s)) z) *
            ((a : ℂ) * f z)).sum := by
  induction ss with
  | nil => simp [poleStandardStep]
  | cons s ss ih =>
    rw [show poleStandardStep h (s :: ss) a F = flow poleDerivative a (wall h s)
      (poleStandardStep h ss a F) from rfl,
      show poleStandardStep k (s :: ss) a F = flow poleDerivative a (wall k s)
      (poleStandardStep k ss a F) from rfl]
    have he := congrFun (coeff_flow_difference poleDerivative poleDerivative_zero a hm
      (wall_agree hprev s) (poleStandardStep_agree hprev ss a F)
      (coeff_wall_zero h s) (coeff_wall_zero k s)) z
    have hZero : coeff 0 (poleStandardStep h ss a F) = f := by
      funext w
      rw [coeff_poleStandardStep_zero]
      exact (by simp : coeff 0 (deckNumerator d a F) w = _).symm.trans (congrFun hf w)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.natCast_apply,
      nsmul_eq_mul, hZero] at he
    rw [he, ih]
    simp only [List.map_cons, List.sum_cons]
    ring

end FormalNeighborhoods
