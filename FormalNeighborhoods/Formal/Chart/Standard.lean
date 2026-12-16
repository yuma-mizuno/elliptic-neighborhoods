module

public import FormalNeighborhoods.Formal.Flow.Poisson
public import FormalNeighborhoods.Polar.Variation

/-!
# The formal chart associated to an ordered wall product

The images of the base and normal variables under the standard action define its chart. Finite truncations are compatible, and the logarithmic Jacobian has the standard volume multiplier.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm Finset

variable {d : Data}

private theorem kappa_nonzero : kappa ≠ 0 := by
  unfold kappa
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

theorem standardStep_base_zero (h : Walls d) (ss : List ℚ) :
    coeff 0 (standardStep h ss Series.base) = fun z ↦ z + d.τ := by
  funext z
  rw [standardStep, coeff_poleStandardStep_zero]
  simp [Series.base]

theorem standardStep_X_zero (h : Walls d) (ss : List ℚ) :
    coeff 0 (standardStep h ss X) = 0 := by
  funext z
  rw [standardStep, coeff_poleStandardStep_zero]
  simp

theorem standardStep_X_one (h : Walls d) (ss : List ℚ) :
    coeff 1 (standardStep h ss X) = d.factor (0,1) := by
  induction ss with
  | nil =>
    funext z
    change coeff 1 (deckNumerator d 0 X) z = _
    simp
  | cons s ss ih =>
    have hX : AgreeBelow 1 (standardStep h ss X) 0 :=
      (agreeBelow_one_iff _ _).mpr ((standardStep_X_zero h ss).trans (map_zero _).symm)
    have hH : AgreeBelow 1 (wall h s) 0 :=
      (agreeBelow_one_iff _ _).mpr ((coeff_wall_zero h s).trans (map_zero _).symm)
    change coeff 1 (poleFlow 0 (wall h s) (standardStep h ss X)) = _
    rw [poleFlow_identity_below 0 Nat.zero_lt_one hH hX 1 (by decide), ih]

theorem standardStep_poisson (h : Walls d) (ss : List ℚ) {F G : Series} (eF : Entire F) (eG : Entire G) :
    standardStep h ss (poisson F G) = poisson (standardStep h ss F) (standardStep h ss G) := by
  induction ss with
  | nil => exact deckNumerator_ad 0 eF eG
  | cons s ss ih =>
    simp only [standardStep, poleStandardStep_cons] at ih ⊢
    rw [ih, poleFlow_poisson (entire_wall h s) (eF.poleStandardStep h ss 0)
      (eG.poleStandardStep h ss 0) (coeff_wall_zero h s)]

private theorem liftCoeff_poleDerivative_eq (F : Series) :
    liftCoeff poleDerivative F = C (fun _ ↦ kappa⁻¹) * dz F := by
  ext j z
  rw [liftCoeff, coeff_mk, coeff_C_mul, coeff_dz]
  simp only [poleDerivative, Pi.mul_apply, div_eq_mul_inv, mul_comm]

theorem poisson_jacobian (Z V : Series) :
    poisson V Z = C (fun _ ↦ kappa⁻¹) * (X * Series.jacobian Z V) := by
  rw [poisson_apply, liftCoeff_poleDerivative_eq, liftCoeff_poleDerivative_eq, euler, euler, Series.jacobian]
  ring

theorem poisson_X_base : poisson X Series.base = C (fun _ ↦ kappa⁻¹) * X := by
  have hD : dz Series.base = 1 := Series.Axis.horizontal_base
  rw [poisson_jacobian, Series.jacobian, derivative_X, hD, Series.base, derivative_C]
  simp

private theorem entire_scalar (r : ℂ) : Entire (C fun _ ↦ r) := by
  intro j z
  rw [coeff_C]
  split_ifs <;> exact analyticAt_const

theorem standardStep_jacobian (h : Walls d) (ss : List ℚ) :
    X * Series.jacobian (standardStep h ss Series.base) (standardStep h ss X) = standardStep h ss X := by
  let c : Series := C (fun _ ↦ kappa⁻¹)
  have hc : IsUnit c := by
    have u : IsUnit (fun _ : ℂ ↦ kappa⁻¹) :=
      isUnit_iff_exists_inv.mpr ⟨fun _ ↦ kappa, funext fun _ ↦ inv_mul_cancel₀ kappa_nonzero⟩
    exact u.map C
  have hPB := standardStep_poisson h ss Entire.X Entire.base
  rw [poisson_X_base, poisson_jacobian] at hPB
  change standardStep h ss (c * X) = c * (X * _) at hPB
  have hmul : standardStep h ss (c * X) = c * standardStep h ss X := by
    have he := poleStandardStep_mul h ss 0 0 (entire_scalar kappa⁻¹) Entire.X
    change standardStep h ss (c * X) = standardStep h ss c * standardStep h ss X at he
    rw [show standardStep h ss c = c from poleStandardStep_scalar h ss kappa⁻¹] at he
    exact he
  rw [hmul] at hPB
  exact hc.mul_right_inj.mp hPB.symm

/-- The chart obtained from the images of the base and normal variables under the standard action
for a finite slope list. -/
def finiteStandardChart (h : Walls d) (ss : List ℚ) : ChartMap :=
  ⟨standardStep h ss Series.base, Series.tail (standardStep h ss X)⟩

theorem finiteStandardChart_transverse (h : Walls d) (ss : List ℚ) :
    X * (finiteStandardChart h ss).R = standardStep h ss X :=
  x_mul_tail_of_zero (standardStep_X_zero h ss)

theorem finiteStandardChart_logJac (h : Walls d) (ss : List ℚ) :
    (finiteStandardChart h ss).logJac = (finiteStandardChart h ss).R := by
  have he : X * Series.jacobian (finiteStandardChart h ss).Z (X * (finiteStandardChart h ss).R) =
      X * (finiteStandardChart h ss).R := by
    rw [finiteStandardChart_transverse h ss]
    exact standardStep_jacobian h ss
  rw [(finiteStandardChart h ss).logJac_eq_jacobian]
  apply PowerSeries.ext
  intro j
  have hc := congrArg (coeff (j+1)) he
  simpa only [coeff_succ_X_mul] using hc

theorem finiteStandardChart_leading (h : Walls d) (ss : List ℚ) :
    coeff 0 (finiteStandardChart h ss).Z = (fun z ↦ z + d.τ) ∧
      coeff 0 (finiteStandardChart h ss).R = d.factor (0,1) := by
  refine ⟨standardStep_base_zero h ss, ?_⟩
  change coeff 0 (Series.tail (standardStep h ss X)) = _
  rw [Series.tail, coeff_mk, standardStep_X_one]

private theorem poleFlow_congr_hamiltonian {H K U : Series} {m k : ℕ}
    (eH : Entire H) (eK : Entire K) (eU : Entire U) (hH₀ : AgreeBelow 1 H 0)
    (hHK : AgreeBelow m H K) (hU : AgreeBelow k U 0) :
    AgreeBelow (m+k) (poleFlow 0 H U) (poleFlow 0 K U) := by
  have hi (i : ℕ) : AgreeBelow (m+k) ((poisson H)^[i] U) ((poisson K)^[i] U) := by
    induction i with
    | zero => intro j hj; rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hOrder := (iterate_ad_order 0 i hH₀ hU).mono (by omega : k ≤ i*1+k)
      have hLeft := adPole_input_raises 0 hOrder eH eK hHK
      have hRight := adPole_input_raises 0 (agreeBelow_zero K 0)
        (eH.iterate_ad eU 0 i) (eK.iterate_ad eU 0 i) ih
      have hLeft' : AgreeBelow (m+k) (poisson H ((poisson H)^[i] U))
          (poisson K ((poisson H)^[i] U)) := by
        rw [poisson_antisymm H _, poisson_antisymm K _]
        intro j hj
        rw [map_neg, map_neg, hLeft j (by omega)]
      exact hLeft'.trans (by simpa only [zero_add] using hRight)
  intro j hj
  change coeff j (flow poleDerivative 0 H U) = coeff j (flow poleDerivative 0 K U)
  rw [coeff_flow, coeff_flow]
  exact sum_congr rfl fun i _ ↦ by rw [hi i j hj]

private theorem wallPrefix_entire (h : Walls d) (ss : List ℚ) {U : Series} (eU : Entire U) :
    Entire (wallPrefix h ss U) := by
  induction ss with
  | nil => exact eU
  | cons s ss ih => exact (entire_wall h s).poleFlow ih 0

private theorem wall_order_one (h : Walls d) (s : ℚ) : AgreeBelow 1 (wall h s) 0 :=
  (agreeBelow_one_iff _ _).mpr ((coeff_wall_zero h s).trans (map_zero _).symm)

private theorem wallPrefix_order (h : Walls d) (ss : List ℚ) {U : Series} {k : ℕ}
    (hU : AgreeBelow k U 0) : AgreeBelow k (wallPrefix h ss U) 0 := by
  induction ss with
  | nil => exact hU
  | cons s ss ih =>
    exact ((poleFlow_identity_below (m := 1) (k := k) 0 Nat.zero_lt_one (wall_order_one h s) ih).mono
      (by omega)).trans ih

theorem wallPrefix_filter_raised (h : Walls d) (ss : List ℚ) {U : Series} {M k : ℕ}
    (eU : Entire U) (hU : AgreeBelow k U 0) :
    letI := Classical.decPred (HitsDegree M)
    AgreeBelow (M+1+k) (wallPrefix h ss U) (wallPrefix h (ss.filter fun s ↦ decide (HitsDegree M s)) U) := by
  classical
  induction ss with
  | nil => exact AgreeBelow.refl _ _
  | cons s ss ih =>
    by_cases hs : HitsDegree M s
    · simp only [wallPrefix, List.foldr_cons, List.filter_cons, hs, decide_true, ite_true]
      exact (AgreeBelow.refl (M+1+k) (wall h s)).flow (D := poleDerivative) (a := 0) ih
    · simp only [List.filter_cons, hs, decide_false, Bool.false_eq_true, ite_false]
      change AgreeBelow (M+1+k) (poleFlow 0 (wall h s) (wallPrefix h ss U)) _
      have he := poleFlow_congr_hamiltonian (entire_wall h s) (by intro j z; simp; exact analyticAt_const)
        (wallPrefix_entire h ss eU) (wall_order_one h s) (wall_agree_zero_of_not_hitsDegree h s hs)
        (wallPrefix_order h ss hU)
      have h0 := zero_flow poleDerivative poleDerivative_zero 0 (wallPrefix h ss U)
      change poleFlow 0 0 (wallPrefix h ss U) = _ at h0
      rw [h0] at he
      exact he.trans ih

private theorem standardStep_depth_raised (h : Walls d) {μ : ℝ} {M N k : ℕ} {ss tt : List ℚ}
    (hs : IsSlopeList d μ M ss) (ht : IsSlopeList d μ N tt) (hNM : N ≤ M) {U : Series}
    (eU : Entire U) (hU : AgreeBelow k U 0) :
    AgreeBelow (N+1+k) (standardStep h ss U) (standardStep h tt U) := by
  classical
  have hD : AgreeBelow k (deckNumerator d 0 U) 0 := fun j hj ↦ by
    simp only [coeff_mk, hU j hj, Pi.zero_apply, map_zero, mul_zero]
    rfl
  have he := wallPrefix_filter_raised (M := N) h ss (eU.deckNumerator (d := d) 0) hD
  rw [(hs.filter_hitsDegree hNM).eq ht] at he
  exact he

theorem finiteStandardChart_agree_of_le (h : Walls d) {μ : ℝ} {M N : ℕ} {ss tt : List ℚ}
    (hs : IsSlopeList d μ M ss) (ht : IsSlopeList d μ N tt) (hNM : N ≤ M) :
    AgreeBelow (N+1) (finiteStandardChart h ss).Z (finiteStandardChart h tt).Z ∧
      AgreeBelow (N+1) (finiteStandardChart h ss).R (finiteStandardChart h tt).R := by
  refine ⟨standardStep_depth_raised h hs ht hNM Entire.base (agreeBelow_zero _ _), ?_⟩
  apply AgreeBelow.of_x_mul_series
  rw [finiteStandardChart_transverse, finiteStandardChart_transverse]
  exact standardStep_depth_raised h hs ht hNM Entire.X ((agreeBelow_one_iff _ _).mpr (by simp))

/-- The unique ordered wall slopes meeting the given cut window and transverse depth. -/
def chosenSlopes (d : Data) (μ : ℝ) (M : ℕ) : List ℚ := (exists_isSlopeList d μ M).choose

theorem chosenSlopes_spec (d : Data) (μ : ℝ) (M : ℕ) : IsSlopeList d μ M (chosenSlopes d μ M) :=
  (exists_isSlopeList d μ M).choose_spec

/-- The full formal chart with finite jets given by the standard wall actions. -/
def standardChart (h : Walls d) (μ : ℝ) : ChartMap :=
  ⟨PowerSeries.mk fun j ↦ coeff j (finiteStandardChart h (chosenSlopes d μ j)).Z,
    PowerSeries.mk fun j ↦ coeff j (finiteStandardChart h (chosenSlopes d μ j)).R⟩

theorem standardChart_agree (h : Walls d) {μ : ℝ} {M : ℕ} {ss : List ℚ} (hs : IsSlopeList d μ M ss) :
    AgreeBelow (M+1) (standardChart h μ).Z (finiteStandardChart h ss).Z ∧
      AgreeBelow (M+1) (standardChart h μ).R (finiteStandardChart h ss).R := by
  constructor <;> intro j hj <;> rw [standardChart, coeff_mk]
  · exact ((finiteStandardChart_agree_of_le h hs (chosenSlopes_spec d μ j) (by omega)).1
      j (Nat.lt_succ_self j)).symm
  · exact ((finiteStandardChart_agree_of_le h hs (chosenSlopes_spec d μ j) (by omega)).2
      j (Nat.lt_succ_self j)).symm

theorem standardChart_isWallAction (h : Walls d) (μ : ℝ) : IsWallAction h μ (standardChart h μ) := by
  intro M
  refine ⟨exists_isSlopeList d μ M, fun ss hs ↦ ?_⟩
  obtain ⟨hZ,hR⟩ := standardChart_agree h hs
  refine ⟨PowerSeries.jet_eq_jet_iff.mpr hZ, PowerSeries.jet_eq_jet_iff.mpr ?_⟩
  rw [← finiteStandardChart_transverse]
  exact AgreeBelow.x_mul_series hR

theorem ChartMap.logJac_agree {A B : ChartMap} {M : ℕ}
    (hZ : AgreeBelow M A.Z B.Z) (hR : AgreeBelow M A.R B.R) : AgreeBelow M A.logJac B.logJac := by
  have he {F G : Series} (h : AgreeBelow M F G) : AgreeBelow M (euler F) (euler G) :=
    fun j hj ↦ by simp only [coeff_euler, h j hj]
  have hd {F G : Series} (h : AgreeBelow M F G) : AgreeBelow M (dz F) (dz G) :=
    fun j hj ↦ by simp only [coeff_dz, h j hj]
  exact ((hR.add (he hR)).mul (hd hZ)).sub ((hd hR).mul (he hZ))

theorem standardChart_logJac (h : Walls d) (μ : ℝ) : (standardChart h μ).logJac = (standardChart h μ).R := by
  apply PowerSeries.ext
  intro j
  obtain ⟨hZ, hR⟩ := standardChart_agree h (chosenSlopes_spec d μ j)
  rw [ChartMap.logJac_agree hZ hR j (Nat.lt_succ_self j), finiteStandardChart_logJac, hR j (Nat.lt_succ_self j)]

theorem standardChart_leading (h : Walls d) (μ : ℝ) :
    coeff 0 (standardChart h μ).Z = (fun z ↦ z + d.τ) ∧
      coeff 0 (standardChart h μ).R = d.factor (0,1) := by
  obtain ⟨hZ, hR⟩ := standardChart_agree h (chosenSlopes_spec d μ 0)
  have he := finiteStandardChart_leading h (chosenSlopes d μ 0)
  exact ⟨(hZ 0 Nat.zero_lt_one).trans he.1, (hR 0 Nat.zero_lt_one).trans he.2⟩

theorem standardChart_isVolume (h : Walls d) (μ : ℝ) : (standardChart h μ).IsVolume 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j z
    rw [coeff_one]
    split_ifs <;> exact analyticAt_const
  · intro j z
    rw [coeff_one]
    split_ifs <;> rfl
  · intro z
    simp
  · rw [standardChart_logJac, ChartMap.act, Series.pull_one]

theorem exists_formal_wall_chart (h : Walls d) (μ : ℝ) :
    ∃ G : ChartMap, IsWallAction h μ G ∧ coeff 0 G.R = d.factor (0,1) ∧ G.IsVolume 1 :=
  ⟨standardChart h μ, standardChart_isWallAction h μ, (standardChart_leading h μ).2,
    standardChart_isVolume h μ⟩

theorem PeriodicSeries.X : PeriodicSeries (X : Series) := by
  intro j z
  rw [coeff_X]
  split_ifs <;> rfl

theorem periodic_poleFlow_base_difference {H : Series} (pH : PeriodicSeries H) :
    PeriodicSeries (poleFlow 0 H Series.base - Series.base) := by
  have hp0 : PeriodicSeries (poisson H Series.base) := by
    have he : euler Series.base = 0 := by simp [euler, Series.base]
    have hd : dz Series.base = 1 := Series.Axis.horizontal_base
    rw [poisson_apply, he, liftCoeff_poleDerivative_eq, hd, mul_one, mul_zero, sub_zero]
    exact pH.euler.mul (fun j z ↦ by rw [coeff_C]; split_ifs <;> rfl)
  have hP (i : ℕ) : PeriodicSeries ((poisson H)^[i+1] Series.base) := by
    induction i with
    | zero => exact hp0
    | succ i ih => rw [Function.iterate_succ_apply']; exact pH.adPole ih 0
  intro j z
  have he (w : ℂ) : coeff j (poleFlow 0 H Series.base - Series.base) w =
      ∑ i ∈ range j, ((i+1).factorial : ℚ)⁻¹ • coeff j ((poisson H)^[i+1] Series.base) w := by
    change coeff j (flow poleDerivative 0 H Series.base - Series.base) w = _
    rw [map_sub, coeff_flow, Finset.sum_range_succ']
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_smul, Function.iterate_zero_apply, add_sub_cancel_right]
  simp only [he, hP _ j z]

theorem standardStep_base_periodic_difference (h : Walls d) (ss : List ℚ) :
    PeriodicSeries (standardStep h ss Series.base - Series.base) := by
  induction ss with
  | nil =>
    have he : deckNumerator d 0 Series.base = Series.base + C (fun _ ↦ d.τ) := by
      ext j z
      simp only [coeff_mk, Series.base, coeff_C, map_add, Pi.add_apply, pow_zero, mul_one]
      split_ifs with hj
      · simp [hj]
      · simp
    change PeriodicSeries (deckNumerator d 0 Series.base - Series.base)
    rw [he, add_sub_cancel_left]
    intro j z
    rw [coeff_C]
    split_ifs <;> rfl
  | cons s ss ih =>
    let H := wall h s
    let F := standardStep h ss Series.base
    have eF := Entire.base.poleStandardStep h ss 0
    have he : poleFlow 0 H (F - Series.base) = poleFlow 0 H F - poleFlow 0 H Series.base :=
      poleFlow_sub (entire_wall h s) eF Entire.base 0
    change PeriodicSeries (poleFlow 0 H F - Series.base)
    rw [show poleFlow 0 H F - Series.base =
        poleFlow 0 H (F - Series.base) + (poleFlow 0 H Series.base - Series.base) by rw [he]; abel]
    have h1 : PeriodicSeries (poleFlow 0 H (F - Series.base)) := (periodic_wall h s).poleFlow ih 0
    have h2 : PeriodicSeries (poleFlow 0 H Series.base - Series.base) :=
      periodic_poleFlow_base_difference (periodic_wall h s)
    intro j z
    simp only [map_add, Pi.add_apply, h1 j z, h2 j z]

theorem standardChart_regular (h : Walls d) (μ : ℝ) :
    Entire (standardChart h μ).Z ∧ Entire (standardChart h μ).R ∧
      PeriodicSeries ((standardChart h μ).Z - Series.base) ∧ PeriodicSeries (standardChart h μ).R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j z
    obtain ⟨hZ, _⟩ := standardChart_agree h (chosenSlopes_spec d μ j)
    rw [hZ j (Nat.lt_succ_self j)]
    exact Entire.base.poleStandardStep h _ 0 j z
  · intro j z
    obtain ⟨_, hR⟩ := standardChart_agree h (chosenSlopes_spec d μ j)
    rw [hR j (Nat.lt_succ_self j), finiteStandardChart, Series.tail, coeff_mk]
    exact Entire.X.poleStandardStep h _ 0 (j+1) z
  · intro j z
    obtain ⟨hZ, _⟩ := standardChart_agree h (chosenSlopes_spec d μ j)
    have hp := standardStep_base_periodic_difference h (chosenSlopes d μ j) j z
    simpa only [map_sub, Pi.sub_apply, hZ j (Nat.lt_succ_self j), finiteStandardChart] using hp
  · intro j
    obtain ⟨_, hR⟩ := standardChart_agree h (chosenSlopes_spec d μ j)
    rw [hR j (Nat.lt_succ_self j), finiteStandardChart, Series.tail, coeff_mk]
    exact PeriodicSeries.X.poleStandardStep h _ 0 (j+1)

end FormalNeighborhoods
