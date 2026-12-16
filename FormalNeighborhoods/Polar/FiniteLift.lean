module

public import FormalNeighborhoods.Polar.Coefficients
public import FormalNeighborhoods.Theta.Bracket.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.Analysis.Complex.Theta.Vanishing

/-!
# Finite polar lifts and passage to the limit

Finite lifts of a prescribed polar part are unique, since negative-degree theta sections vanish. Compatible finite lifts characterize the existence of a full formal lift.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

variable {d : Data} {h : Walls d} {μ : ℝ}

theorem poleStandardStep_coeff_sub_of_agree (h : Walls d) (ss : List ℚ) (a : ℕ) {j : ℕ}
    (hj : 0 < j) {U V : Series} (e : AgreeBelow j U V) (z : ℂ) :
    coeff j (poleStandardStep h ss a U) z - coeff j (poleStandardStep h ss a V) z =
      d.factor (0, 1) z ^ j * (d.factor (0, 1) z)⁻¹ ^ a *
        (coeff j U (z + d.τ) - coeff j V (z + d.τ)) := by
  induction ss with
  | nil =>
    simp only [poleStandardStep, List.foldr_nil, coeff_mk]
    rw [mul_sub]
  | cons s ss ih =>
    change coeff j (flow poleDerivative a (wall h s) (poleStandardStep h ss a U)) z -
      coeff j (flow poleDerivative a (wall h s) (poleStandardStep h ss a V)) z = _
    have hdiff := congrFun (coeff_flow_difference poleDerivative poleDerivative_zero a hj
      (show AgreeBelow j (wall h s) (wall h s) from fun _ _ ↦ rfl)
      (poleStandardStep_input_agree h ss a j e) (coeff_wall_zero h s) (coeff_wall_zero h s)) z
    simp only [sub_self, mul_zero, zero_mul, add_zero, Pi.sub_apply] at hdiff
    exact hdiff.trans ih

theorem negative_theta_zero {q : ℕ} (hq : 0 < q) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hp : Function.Periodic f 1)
    (he : ∀ z, f z = d.factor (0, 1) z ^ q * f (z + d.τ)) : f = 0 := by
  have hmem : f ∈ TauCeti.thetaSections (d.n*q) (-d.τ) 0 0 := by
    refine TauCeti.mem_thetaSections_iff.mpr ⟨hf, fun z ↦ by simpa using hp z, fun z ↦ ?_⟩
    have hz := he (z - d.τ)
    rw [sub_add_cancel] at hz
    change f (z + -d.τ) = _
    rw [← sub_eq_add_neg, hz, Data.factor, TauCeti.thetaFactor_zero_one,
      ← Complex.exp_natCast_mul]
    congr 2
    push_cast
    ring
  rw [TauCeti.thetaSections_eq_bot_of_im_nonpos (d.n*q) (Nat.mul_pos d.hn hq) _
    (by simpa using d.hτ.le) 0 0, Submodule.mem_bot] at hmem
  exact hmem

private theorem agree_of_invariant (h : Walls d) (ss : List ℚ) (a M : ℕ)
    {U V : Series} (hU : Entire U) (hV : Entire V)
    (pU : PeriodicSeries U) (pV : PeriodicSeries V)
    (eU : EqBelow (M+1) (poleStandardStep h ss a U) U)
    (eV : EqBelow (M+1) (poleStandardStep h ss a V) V)
    (e : EqBelow (a+1) U V) : EqBelow (M+1) U V := by
  have hc := PowerSeries.jet_eq_jet_iff.mp e
  have hcU := PowerSeries.jet_eq_jet_iff.mp eU
  have hcV := PowerSeries.jet_eq_jet_iff.mp eV
  apply PowerSeries.jet_eq_jet_iff.mpr
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hja : j < a+1
    · exact hc j hja
    · have hq : 0 < j-a := by omega
      have hsum : a + (j-a) = j := by omega
      have hdeck (z : ℂ) : d.factor (0, 1) z ^ j * (d.factor (0, 1) z)⁻¹ ^ a =
          d.factor (0, 1) z ^ (j-a) := by
        conv_lhs => rw [← hsum, pow_add, mul_comm, ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ (d.factor_nonzero _ _), one_pow, one_mul]
      have hdiff (z : ℂ) := poleStandardStep_coeff_sub_of_agree h ss a (by omega : 0 < j)
        (fun k hk ↦ ih k hk (by omega)) z
      simp only [hcU j hj, hcV j hj, hdeck] at hdiff
      have hz := negative_theta_zero (d := d) hq
        (f := coeff j U - coeff j V)
        (fun z ↦ ((hU j z).sub (hV j z)).differentiableAt)
        (fun z ↦ by simp only [Pi.sub_apply, pU j z, pV j z])
        hdiff
      exact sub_eq_zero.mp hz

/-- Finite lifts of the same polar part, to the same transverse order, have identical numerators. -/
theorem finiteLift_subsingleton (h : Walls d) (μ : ℝ) (a b : ℕ) (F : Series) :
    {U | IsPoleJet h μ a b U ∧ EqBelow (a+1) U F}.Subsingleton := by
  intro U hU V hV
  rcases hU with ⟨⟨heU, hpU, htU, hstepU⟩, hF⟩
  rcases hV with ⟨⟨heV, hpV, htV, hstepV⟩, hG⟩
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ (a+b)
  have heq := PowerSeries.jet_eq_jet_iff.mp
    (agree_of_invariant h ss a (a+b) heU heV hpU hpV (hstepU ss hs) (hstepV ss hs)
      (hF.trans hG.symm))
  apply PowerSeries.ext
  intro j
  by_cases hj : j < a+b+1
  · exact heq j hj
  · rw [htU j (by omega), htV j (by omega)]

theorem fullLift_subsingleton (h : Walls d) (μ : ℝ) (a : ℕ) (F : Series) :
    {U | IsPoleNumerator h μ a U ∧ EqBelow (a+1) U F}.Subsingleton := by
  intro U hU V hV
  rcases hU with ⟨⟨heU, hpU, hstepU⟩, hF⟩
  rcases hV with ⟨⟨heV, hpV, hstepV⟩, hG⟩
  apply PowerSeries.ext
  intro j
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ j
  exact PowerSeries.jet_eq_jet_iff.mp
    (agree_of_invariant h ss a j heU heV hpU hpV (hstepU j ss hs) (hstepV j ss hs)
      (hF.trans hG.symm)) j (by omega)

/-- Rays introduced at a deeper truncation carry no terms through the shallower depth. -/
theorem poleStandardStep_depth_agree {M N : ℕ} (hMN : M ≤ N) {ss tt : List ℚ}
    (hs : IsSlopeList d μ N ss) (ht : IsSlopeList d μ M tt) (h : Walls d) (a : ℕ) (U : Series) :
    AgreeBelow (M+1) (poleStandardStep h ss a U) (poleStandardStep h tt a U) := by
  have hsub (s : ℚ) (hst : s ∈ tt) : s ∈ ss := by
    rcases (ht.2 s).mp hst with ⟨hl, hu, j, hj, hjM, p, hp⟩
    exact (hs.2 s).mpr ⟨hl, hu, j, hj, hjM.trans hMN, p, hp⟩
  let keep := fun s : ℚ ↦ decide (s ∈ tt)
  have hfilter : ss.filter keep = tt :=
    (hs.1.sublist List.filter_sublist).eq_of_mem_iff ht.1 fun s ↦ by
      simp only [List.mem_filter, keep, decide_eq_true_eq]
      exact ⟨And.right, fun hst ↦ ⟨hsub s hst, hst⟩⟩
  have hzero (s : ℚ) (hss : s ∈ ss) (hst : s ∉ tt) : AgreeBelow (M+1) (wall h s) 0 := by
    obtain ⟨hl, hu, _⟩ := (hs.2 s).mp hss
    intro j hj
    funext z
    simp only [wall, coeff_mk, map_zero, Pi.zero_apply]
    split_ifs with hmode
    · exact (hst ((ht.2 s).mpr ⟨hl, hu, j, hmode.1, by omega, _, hmode.2.symm⟩)).elim
    · rfl
  rw [← hfilter]
  suffices ∀ xs : List ℚ, (∀ s ∈ xs, s ∈ ss) → AgreeBelow (M+1)
      (poleStandardStep h xs a U) (poleStandardStep h (xs.filter keep) a U) from
    this ss fun _ hs ↦ hs
  intro xs
  induction xs with
  | nil => exact fun _ _ _ ↦ rfl
  | cons s xs ih =>
    intro hxs
    have htail := ih fun t ht ↦ hxs t (List.mem_cons_of_mem _ ht)
    have hhead := hxs s List.mem_cons_self
    by_cases hst : s ∈ tt
    · have hkeep : keep s = true := decide_eq_true hst
      rw [List.filter_cons, hkeep]
      change AgreeBelow (M+1) (flow poleDerivative a (wall h s) (poleStandardStep h xs a U))
        (flow poleDerivative a (wall h s) (poleStandardStep h (xs.filter keep) a U))
      exact (show AgreeBelow (M+1) (wall h s) (wall h s) from fun _ _ ↦ rfl).flow htail
    · have hkeep : keep s = false := decide_eq_false hst
      rw [List.filter_cons, hkeep]
      change AgreeBelow (M+1) (flow poleDerivative a (wall h s) (poleStandardStep h xs a U))
        (poleStandardStep h (xs.filter keep) a U)
      have hflow := (hzero s hhead hst).flow (D := poleDerivative) (a := a) htail
      rw [zero_flow poleDerivative poleDerivative_zero] at hflow
      exact hflow

private theorem trunc_regular (M : ℕ) {U : Series} (he : Entire U) (hp : PeriodicSeries U) :
    Entire (trunc M U) ∧ PeriodicSeries (trunc M U) := by
  constructor
  · intro j z
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs
    · exact he j z
    · exact analyticAt_const
  · intro j
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs
    · exact hp j
    · exact fun _ ↦ rfl

theorem IsPoleJet.trim {a b c : ℕ} {U : Series} (hU : IsPoleJet h μ a b U) (hc : c ≤ b) :
    IsPoleJet h μ a c (trunc (a+c+1) U) := by
  rcases hU with ⟨he, hp, _, hInv⟩
  have hReg := trunc_regular (a+c+1) he hp
  refine ⟨hReg.1, hReg.2, fun j hj ↦ ?_, fun ss hs ↦ ?_⟩
  · rw [Polynomial.coeff_coe, coeff_trunc, ite_eq_right (by omega)]
  obtain ⟨tt, ht⟩ := exists_isSlopeList d μ (a+b)
  have hagree : AgreeBelow (a+c+1) (trunc (a+c+1) U : Series) U :=
    fun _ hj ↦ coeff_coe_trunc_of_lt hj
  have hDepth := poleStandardStep_depth_agree (by omega : a+c ≤ a+b) ht hs h a U
  have hInput := poleStandardStep_input_agree h ss a (a+c+1) hagree
  have hHigh := PowerSeries.jet_eq_jet_iff.mp (hInv tt ht)
  exact PowerSeries.jet_eq_jet_iff.mpr fun j hj ↦
    (hInput j hj).trans ((hDepth j hj).symm.trans ((hHigh j (by omega)).trans (hagree j hj).symm))

theorem IsPoleNumerator.trim {a b : ℕ} {U : Series} (hU : IsPoleNumerator h μ a U) :
    IsPoleJet h μ a b (trunc (a+b+1) U) := by
  rcases hU with ⟨he, hp, hInv⟩
  have hReg := trunc_regular (a+b+1) he hp
  refine ⟨hReg.1, hReg.2, fun j hj ↦ ?_, fun ss hs ↦ ?_⟩
  · rw [Polynomial.coeff_coe, coeff_trunc, ite_eq_right (by omega)]
  have hagree : AgreeBelow (a+b+1) (trunc (a+b+1) U : Series) U :=
    fun _ hj ↦ coeff_coe_trunc_of_lt hj
  have hInput := poleStandardStep_input_agree h ss a (a+b+1) hagree
  have hStep := PowerSeries.jet_eq_jet_iff.mp (hInv (a+b) ss hs)
  exact PowerSeries.jet_eq_jet_iff.mpr fun j hj ↦
    (hInput j hj).trans ((hStep j hj).trans (hagree j hj).symm)

/-- Finite extensions glue because their polynomial representatives are unique. -/
theorem fullLift_nonempty_iff_finite (h : Walls d) (μ : ℝ) (a : ℕ) (F : Series) :
    {U | IsPoleNumerator h μ a U ∧ EqBelow (a+1) U F}.Nonempty ↔
      ∀ b, {U | IsPoleJet h μ a b U ∧ EqBelow (a+1) U F}.Nonempty := by
  constructor
  · rintro ⟨U, hU, hF⟩ b
    exact ⟨trunc (a+b+1) U, hU.trim,
      (PowerSeries.jet_eq_jet_iff.mpr (fun _ hj ↦ coeff_coe_trunc_of_lt (by omega))).trans hF⟩
  · intro hFinite
    choose U hU hF using hFinite
    have hcoh {b c : ℕ} (hc : c ≤ b) :
        (trunc (a+c+1) (U b) : Series) = U c :=
      finiteLift_subsingleton h μ a c F
        ⟨(hU b).trim hc, (PowerSeries.jet_eq_jet_iff.mpr
          (fun _ hj ↦ coeff_coe_trunc_of_lt (by omega))).trans (hF b)⟩ ⟨hU c, hF c⟩
    let V : Series := PowerSeries.mk fun j ↦ coeff j (U (j-a))
    have hvcoeff (j : ℕ) : coeff j V = coeff j (U (j-a)) := coeff_mk _ _
    have hv (b : ℕ) : AgreeBelow (a+b+1) V (U b) := by
      intro j hj
      have hcb : j-a ≤ b := by omega
      rw [hvcoeff, ← hcoh hcb]
      exact coeff_coe_trunc_of_lt (by omega)
    refine ⟨V, ⟨?_, ?_, fun M ss hs ↦ ?_⟩, ?_⟩
    · intro j z
      rw [hvcoeff]
      exact (hU (j-a)).1 j z
    · intro j
      rw [hvcoeff]
      exact (hU (j-a)).2.1 j
    · obtain ⟨tt, ht⟩ := exists_isSlopeList d μ (a+M)
      have hDepth := poleStandardStep_depth_agree (by omega : M ≤ a+M) ht hs h a (U M)
      have hInput := poleStandardStep_input_agree h ss a (M+1)
        (fun j hj ↦ hv M j (by omega))
      have hStep := PowerSeries.jet_eq_jet_iff.mp ((hU M).2.2.2 tt ht)
      exact PowerSeries.jet_eq_jet_iff.mpr fun j hj ↦
        (hInput j hj).trans ((hDepth j hj).symm.trans ((hStep j (by omega)).trans
          (hv M j (by omega)).symm))
    · exact (PowerSeries.jet_eq_jet_iff.mpr (fun j hj ↦ hv 0 j (by omega))).trans (hF 0)

end FormalNeighborhoods
