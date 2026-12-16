module

public import FormalNeighborhoods.Theta.Cubic.Deck.Map
public import FormalNeighborhoods.Formal.Normalize.Unique
import FormalNeighborhoods.Formal.LocalInverse
import TauCeti.RingTheory.PowerSeries.Binomial

/-! # Transport of the cubic coordinates into the normalized wall chart -/

public section
noncomputable section
namespace FormalNeighborhoods

open PowerSeries Filter WallConstantTerm
open scoped Topology

/-- A principal unit with periodic entire coefficients has a principal cubic root. -/
theorem exists_cubic_root {R : Series} (eR : Entire R) (pR : PeriodicSeries R)
    (hR : coeff 0 R = 1) : ∃ Q : Series, Entire Q ∧ PeriodicSeries Q ∧ coeff 0 Q = 1 ∧ Q^3 = R := by
  let L : PowerSeries CubicPresentation.CylinderFunctions := PowerSeries.mk fun j ↦
    ⟨coeff j R, fun z ↦ (eR j z).differentiableAt, pR j⟩
  have hL : constantCoeff L = 1 := by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply]
    dsimp only [L]
    rw [coeff_mk]
    exact hR
  let e := CubicPresentation.cylinderFunctions.val.toRingHom
  have he : PowerSeries.map e L = R := by
    ext j z
    rw [PowerSeries.coeff_map]
    dsimp only [L]
    rw [coeff_mk]
    rfl
  let L' := L.binomialPow (1/3 : ℚ)
  have he₃ : L'^3 = L := by
    dsimp only [L']
    rw [pow_binomialPow hL, show (3 : ℕ) • (1/3 : ℚ) = 1 by norm_num, binomialPow_one hL]
  refine ⟨PowerSeries.map e L', ?_, ?_, ?_, ?_⟩
  · intro j z
    rw [PowerSeries.coeff_map]
    exact (coeff j L').property.1.analyticAt z
  · intro j
    rw [PowerSeries.coeff_map]
    exact (coeff j L').property.2
  · rw [PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply]
    dsimp only [L']
    rw [constantCoeff_binomialPow hL, map_one]
  · rw [← map_pow, he₃, he]

private theorem entire_hol_univ {F : Series} (hF : Entire F) : Series.hol Set.univ F :=
  fun j z _ ↦ (hF j z).differentiableAt.differentiableWithinAt

private theorem hol_univ_entire {F : Series} (hF : Series.hol Set.univ F) : Entire F :=
  fun j z ↦ (hF j).analyticAt (by simp)

theorem ChartMap.act_injective_on_entire_base_one {B : ChartMap}
    (hZ : coeff 0 B.Z = id) (hR : coeff 0 B.R = 1)
    {F G : Series} (hF : Entire F) (hG : Entire G) (he : B.act F = B.act G) : F = G := by
  apply PowerSeries.ext
  intro j
  funext z
  apply Series.sameOn_of_pull_sameOn (U := Set.univ) isOpen_univ
    (entire_hol_univ hF) (entire_hol_univ hG) (Z := B.Z) (V := PowerSeries.X*B.R)
    (fun z _ ↦ congrFun hZ z) (fun z _ ↦ by simp) (fun z _ ↦ by simp [hR]) ?_ z (Set.mem_univ z) j
  change Series.sameOn Set.univ (B.act F) (B.act G)
  rw [he]
  exact fun _ _ _ ↦ rfl

/-- The pullback of a chart tangent to the normal framing has a periodic entire inverse. -/
theorem ChartMap.exists_periodic_entire_act_eq {B : ChartMap} {U : Series}
    (eZ : Entire B.Z) (eR : Entire B.R) (pZ : PeriodicSeries (B.Z-Series.base))
    (pR : PeriodicSeries B.R) (hZ : coeff 0 B.Z = id) (hR : coeff 0 B.R = 1)
    (eU : Entire U) (pU : PeriodicSeries U) :
    ∃ F, Entire F ∧ PeriodicSeries F ∧ B.act F = U := by
  obtain ⟨F, hF, hE⟩ := Series.exists_hol_pull_eq (U := Set.univ) isOpen_univ (Z := B.Z)
    (V := PowerSeries.X*B.R) (Q := U) (entire_hol_univ eZ) (entire_hol_univ (Entire.X.mul eR))
    (entire_hol_univ eU) (fun z _ ↦ congrFun hZ z) (fun z _ ↦ by simp) (fun z _ ↦ by simp [hR])
  have eF := hol_univ_entire hF
  have he : B.act F = U := by
    ext j z
    exact hE z (Set.mem_univ z) j
  refine ⟨F, eF, ?_, he⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let P : Series := (trunc m F : Series)
    have hP (j : ℕ) : coeff j P = if j < m then coeff j F else 0 := by
      dsimp only [P]
      rw [Polynomial.coeff_coe, coeff_trunc]
    have pP : PeriodicSeries P := fun j ↦ by
      rw [hP]
      split_ifs with hj
      · exact ih j hj
      · exact fun _ ↦ rfl
    have eP : Entire P := fun j z ↦ by
      rw [hP]
      split_ifs with hj
      · exact eF j z
      · exact analyticAt_const
    have pQ : PeriodicSeries (B.act P) :=
      Series.pull_periodic_of_shift (t := 0)
        (funext fun z ↦ by simpa only [add_zero, id_eq] using congrFun hZ z)
        (by simpa only [hZ, Series.base] using pZ)
        (PeriodicSeries.mul PeriodicSeries.X pR) pP
    have eq (z : ℂ) : coeff m F z = coeff m U z - coeff m (B.act P) z := by
      have hh := Series.coeff_pull_of_vanish (F := F-P) (Z := B.Z) (V := PowerSeries.X*B.R)
        (z := z) (by simp) m (fun j hj ↦ by simp [map_sub, hP j, hj])
      rw [Series.pull_sub_entire eF eP] at hh
      change coeff m (B.act F - B.act P) z = _ at hh
      rw [he, map_sub, Pi.sub_apply, hZ, id_eq, coeff_succ_X_mul, hR, Pi.one_apply,
        one_pow, mul_one, map_sub, hP, ite_eq_right (lt_irrefl _), sub_zero] at hh
      exact hh.symm
    intro z
    rw [eq, eq, pU m z, pQ m z]

theorem Normalizes.compose_equation {d : Data} {G B : ChartMap} {u : Series} {c : ℂ → ℂ}
    {h : Walls d} {μ : ℝ} (hB : Normalizes G u c h μ B) :
    G.compose B = B.compose (standardChart h μ) := by
  have hBZ := hB.1
  have hBR := hB.2.1
  have hS := standardChart_regular h μ
  have hV : G.act (PowerSeries.X*B.R) = B.act (PowerSeries.X*(standardChart h μ).R) := by
    apply PowerSeries.ext
    intro j
    obtain ⟨ss, hs⟩ := exists_isSlopeList d μ j
    have he := (PowerSeries.jet_eq_jet_iff.mp
      (hB.2.2.2.2.2.2.2 j ss hs).2) j (by omega)
    rw [he, ← finiteStandardChart_transverse]
    exact B.act_agree (AgreeBelow.x_mul_series (standardChart_agree h hs).2.symm)
      j (by omega)
  rw [← B.act_transverse, ← (standardChart h μ).act_transverse,
    ← ChartMap.compose_act hBZ hBR Entire.X, ← ChartMap.compose_act hS.1 hS.2.1 Entire.X,
    ChartMap.act_transverse, ChartMap.act_transverse] at hV
  cases h₁ : G.compose B with
  | mk z r =>
    cases h₂ : B.compose (standardChart h μ) with
    | mk z' r' =>
      have hz := hB.base_equation
      change (G.compose B).Z = (B.compose (standardChart h μ)).Z at hz
      rw [h₁, h₂] at hz hV
      cases hz
      cases PowerSeries.X_mul_cancel hV
      rfl


private theorem Entire.cubic_power {F : Series} (eF : Entire F) (n : ℕ) : Entire (F^n) := by
  induction n with
  | zero =>
    intro j z
    rw [pow_zero, coeff_one]
    split_ifs <;> exact analyticAt_const
  | succ n ih => simpa only [pow_succ] using ih.mul eF

private theorem ChartMap.act_cubic_power (G : ChartMap) {F : Series} (eF : Entire F) (n : ℕ) :
    G.act (F^n) = (G.act F)^n := by
  induction n with
  | zero => simp [G.act_one]
  | succ n ih => rw [pow_succ, G.act_mul (eF.cubic_power n) eF, ih, pow_succ]

private theorem ChartMap.act_aeval_entire {ι : Type*} (G : ChartMap) (F : ι → Series)
    (hF : ∀ i, Entire (F i)) (p : MvPolynomial ι ℂ) :
    G.act (MvPolynomial.aeval F p) = MvPolynomial.aeval (fun i ↦ G.act (F i)) p :=
  Series.pull_aeval_entire (coeff_zero_X_mul _) F hF p

/-- After normalization, the three coordinate lifts have the same boundary values and satisfy
both the cubic equation and invariance of all homogeneous pole fractions. -/
theorem Normalizes.transport_cubic {d : Data} {G B : ChartMap} {u : Series}
    {h : Walls d} {μ : ℝ} (hB : Normalizes G u 1 h μ B)
    (y : Fin 3 → Series) (ey : ∀ i, Entire (y i)) (py : ∀ i, PeriodicSeries (y i))
    (Λ : Series) (hy : ∀ i, G.act (y i) = Λ*y i) (hGR : G.R = Λ^3)
    (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous 3)
    (hEq : MvPolynomial.aeval y F = PowerSeries.X) :
    ∃ Y : Fin 3 → Series, (∀ i, Entire (Y i) ∧ PeriodicSeries (Y i) ∧ coeff 0 (Y i) = coeff 0 (y i)) ∧
      MvPolynomial.aeval Y F = PowerSeries.X ∧
      ∀ m (p : MvPolynomial (Fin 3) ℂ), p.IsHomogeneous (3*m) →
        (standardChart h μ).act (MvPolynomial.aeval Y p) =
          (standardChart h μ).R ^ m * MvPolynomial.aeval Y p := by
  let S := standardChart h μ
  have eBZ := hB.1
  have eBR := hB.2.1
  have pBZ := hB.2.2.1
  have pBR := hB.2.2.2.1
  have hBZ := hB.2.2.2.2.1
  have hBR := hB.2.2.2.2.2.1
  have eSZ := (standardChart_regular h μ).1
  have eSR := (standardChart_regular h μ).2.1
  have he := hB.compose_equation
  obtain ⟨Q, eQ, pQ, hQ, hQ₃⟩ := exists_cubic_root eBR pBR hBR
  have hY (i : Fin 3) : ∃ U, Entire U ∧ PeriodicSeries U ∧ B.act U = Q * y i :=
    ChartMap.exists_periodic_entire_act_eq eBZ eBR pBZ pBR hBZ hBR
      (eQ.mul (ey i)) (PeriodicSeries.mul pQ (py i))
  choose Y eY pY hB_Y using hY
  have hEval {n : ℕ} (p : MvPolynomial (Fin 3) ℂ) (hp : p.IsHomogeneous n) :
      B.act (MvPolynomial.aeval Y p) = Q^n * MvPolynomial.aeval y p := by
    rw [B.act_aeval_entire Y eY]
    simp_rw [hB_Y]
    exact aeval_mul_common hp Q y
  refine ⟨Y, fun i ↦ ⟨eY i, pY i, ?_⟩, ?_, ?_⟩
  · have hh := congrArg (coeff 0) (hB_Y i)
    funext z
    have hh' := congrFun hh z
    rw [ChartMap.act, Series.coeff_zero_pull, hBZ, id_eq] at hh'
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, Pi.mul_apply] at hh'
    simpa only [← coeff_zero_eq_constantCoeff_apply, hQ, Pi.one_apply, one_mul] using hh'
  · apply ChartMap.act_injective_on_entire_base_one hBZ hBR (Entire.aeval_polynomial Y eY F) Entire.X
    rw [hEval F hF, hQ₃, hEq, B.act_transverse, mul_comm]
  · intro m p hp
    change S.act (MvPolynomial.aeval Y p) = S.R ^ m * MvPolynomial.aeval Y p
    have eYP := Entire.aeval_polynomial Y eY p
    apply ChartMap.act_injective_on_entire_base_one hBZ hBR (S.act_entire eSZ eSR eYP)
      ((eSR.cubic_power m).mul eYP)
    rw [← ChartMap.compose_act eSZ eSR eYP, ← he, ChartMap.compose_act eBZ eBR eYP,
      hEval p hp, pow_mul, hQ₃, G.act_mul (eBR.cubic_power m) (Entire.aeval_polynomial y ey p),
      G.act_cubic_power eBR, G.act_aeval_entire y ey,
      B.act_mul (eSR.cubic_power m) eYP, B.act_cubic_power eSR, hEval p hp, pow_mul, hQ₃]
    simp_rw [hy]
    rw [aeval_mul_common hp, pow_mul, ← hGR]
    have hR : G.R * G.act B.R = B.R * B.act S.R := congrArg ChartMap.R he
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
    rw [mul_comm (G.act B.R), hR, mul_comm B.R]

/-- The order-a numerator step is the ordinary Taylor pullback divided by the a-th power
of the normal multiplier. The identity is written without division. -/
theorem finiteStandardChart_act_eq_mul_poleStep {d : Data} (h : Walls d) (ss : List ℚ) (a : ℕ)
    (F : Series) (eF : Entire F) :
    (finiteStandardChart h ss).act F =
      (finiteStandardChart h ss).R ^ a * poleStandardStep h ss a F := by
  have hp (m : ℕ) : poleStandardStep h ss m (PowerSeries.X^m * F) =
      PowerSeries.X^m * standardStep h ss F := by
    induction m with
    | zero => simp [standardStep]
    | succ m ih => rw [pow_succ', mul_assoc, poleStandardStep_x_mul, ih, ← mul_assoc]
  have hX (m : ℕ) : standardStep h ss ((PowerSeries.X : Series)^m) = (standardStep h ss PowerSeries.X)^m := by
    induction m with
    | zero =>
      rw [pow_zero, pow_zero]
      exact (finiteStandardChart_substitution h ss (Entire.X.cubic_power 0)).symm.trans
        (finiteStandardChart h ss).act_one
    | succ m ih =>
      rw [pow_succ, standardStep, poleStandardStep_mul h ss 0 0 (Entire.X.cubic_power m) Entire.X]
      exact congrArg (· * _) ih
  have he := poleStandardStep_mul h ss 0 a (Entire.X.cubic_power a) eF
  rw [zero_add, hp] at he
  change PowerSeries.X ^ a * standardStep h ss F =
    standardStep h ss (PowerSeries.X ^ a) * poleStandardStep h ss a F at he
  rw [hX, ← finiteStandardChart_transverse, mul_pow, mul_assoc] at he
  have hc : standardStep h ss F = (finiteStandardChart h ss).R ^ a * poleStandardStep h ss a F := by
    ext j z
    simpa only [coeff_X_pow_mul] using congrFun (congrArg (coeff (j+a)) he) z
  rw [finiteStandardChart_substitution h ss eF]
  exact hc

/-- A pole-invariance identity for the full wall chart implies invariance in every finite jet. -/
theorem isPoleNumerator_of_act_eq {d : Data} (h : Walls d) (μ : ℝ) (a : ℕ) (F : Series)
    (eF : Entire F) (pF : PeriodicSeries F)
    (he : (standardChart h μ).act F = (standardChart h μ).R ^ a * F) :
    IsPoleNumerator h μ a F := by
  refine ⟨eF, pF, fun M ss hs ↦ ?_⟩
  apply PowerSeries.jet_eq_jet_iff.mpr
  let R := (finiteStandardChart h ss).R
  have hact := standardChart_act_agree h hs eF
  rw [he, ← finiteStandardChart_substitution h ss eF, finiteStandardChart_act_eq_mul_poleStep h ss a F eF] at hact
  have hR := ((standardChart_agree h hs).2.pow a).mul (AgreeBelow.refl (M+1) F)
  have hc : AgreeBelow (M+1) (R^a * poleStandardStep h ss a F) (R^a * F) := hact.symm.trans hR
  have hR0 : coeff 0 R = d.factor (0,1) := (finiteStandardChart_leading h ss).2
  have hu : IsUnit (R^a) := by
    apply IsUnit.pow
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, hR0, Pi.isUnit_iff]
    intro z
    exact isUnit_iff_ne_zero.mpr (TauCeti.thetaFactor_ne_zero _ _ _)
  obtain ⟨v, hv⟩ := hu
  rw [← hv] at hc
  have H := (AgreeBelow.refl (M+1) ((↑(v⁻¹) : Series))).mul hc
  intro j hj
  simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using H j hj

end FormalNeighborhoods