module

public import FormalNeighborhoods.DegreeNine.Analytic.Obstruction
public import FormalNeighborhoods.Formal.Family.Laurent
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Analytic dependence of deck corrections

The positive-weight deck equation couples Fourier modes in each residue class.
At weight zero the nonconstant modes are solved separately. Both corrections
vary holomorphically with the period and the additive base coordinate.
-/

public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods LaurentDifference Filter Function MeasureTheory
open scoped Topology

private theorem gaussianWeight_analyticAt (n b : ℕ) (j : ℤ) (τ : ℂ) :
    AnalyticAt ℂ (fun t ↦ gaussianWeight n b t j) τ := by
  unfold gaussianWeight
  fun_prop

private theorem gaussianWeight_ne_zero (n b : ℕ) (j : ℤ) (τ : ℂ) :
    gaussianWeight n b τ j ≠ 0 := Complex.exp_ne_zero _

/-- Each mode of the positive-weight deck correction is analytic in the period if the input
modes are analytic there. -/
theorem positiveLaurentCoeff_analyticAt (n b : ℕ) [NeZero (n*b)] {τ : ℂ}
    {r : ℂ → ℤ → ℂ} (hr : ∀ q, AnalyticAt ℂ (fun t ↦ r t q) τ) (p : ℤ) :
    AnalyticAt ℂ (fun t ↦ positiveLaurentCoeff n b t (r t) p) τ := by
  let e := Int.divModEquiv (n*b)
  let q := (e p).1
  let i := (e p).2
  let f (j : ℤ) (t : ℂ) := r t (residueIndex (n*b) i j) / gaussianWeight n b t (residueIndex (n*b) i j)
  have hf (j : ℤ) : AnalyticAt ℂ (f j) τ :=
    (hr _).div (gaussianWeight_analyticAt _ _ _ _) (gaussianWeight_ne_zero _ _ _ _)
  have hsum : AnalyticAt ℂ (fun t ↦ backwardsSum (fun j ↦ f j t) q) τ := by
    cases q with
    | ofNat q =>
      have h := Finset.analyticAt_sum (Finset.range q) (f := fun l : ℕ ↦ f (l : ℤ))
        fun l _ ↦ hf l
      exact h.neg.congr (Filter.Eventually.of_forall fun t ↦ by
        simp only [Pi.neg_apply, Finset.sum_apply, backwardsSum])
    | negSucc q =>
      have h := Finset.analyticAt_sum (Finset.range (q+1)) (f := fun l : ℕ ↦ f (-(l : ℤ)-1))
        fun l _ ↦ hf (-(l : ℤ)-1)
      exact h.congr (Filter.Eventually.of_forall fun t ↦ by
        simp only [Finset.sum_apply, backwardsSum])
  exact (gaussianWeight_analyticAt n b p τ).mul hsum

/-- The degree-zero deck correction is analytic in the period at an upper-half-plane
point when all input modes are analytic there. -/
theorem zeroLaurentCoeff_analyticAt {τ : ℂ} (hτ : 0 < τ.im)
    {r : ℂ → ℤ → ℂ} (hr : ∀ q, AnalyticAt ℂ (fun t ↦ r t q) τ) (p : ℤ) :
    AnalyticAt ℂ (fun t ↦ zeroLaurentCoeff t (r t) p) τ := by
  by_cases hp : p = 0
  · subst p
    simpa [zeroLaurentCoeff] using (analyticAt_const (v := (0 : ℂ)) (x := τ))
  · have hc : 0 < 2 * Real.pi * τ.im := mul_pos Real.two_pi_pos hτ
    have hgap := norm_spectral_gap_of_le τ hc le_rfl hp
    have hne := norm_pos_iff.mp ((spectral_gap_pos hc).trans_le hgap)
    exact (hr p).div (by fun_prop) hne

private theorem rapid_summable {r : ℤ → ℂ} {B C : ℝ} (hB : 0 < B)
    (hr : ∀ j, ‖r j‖ * (2*B)^j.natAbs ≤ C) :
    Summable (fun j ↦ ‖r j‖ * B^j.natAbs) ∧
      (∑' j, ‖r j‖ * B^j.natAbs) ≤ C * ∑' j : ℤ, (1/2 : ℝ)^j.natAbs := by
  have hgeom : Summable (fun j : ℤ ↦ (1/2 : ℝ)^j.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using summable_geometric_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  have hle (j : ℤ) : ‖r j‖ * B^j.natAbs ≤ C * (1/2 : ℝ)^j.natAbs := by
    have h := hr j
    rw [mul_pow, mul_left_comm, mul_comm ((2 : ℝ)^j.natAbs),
      ← le_div_iff₀ (by positivity : 0 < (2 : ℝ)^j.natAbs), div_eq_mul_inv, ← inv_pow] at h
    simpa only [one_div] using h
  have hsum := (hgeom.mul_left C).of_nonneg_of_le (fun _ ↦ by positivity) hle
  exact ⟨hsum, (hsum.tsum_le_tsum hle (hgeom.mul_left C)).trans_eq (tsum_mul_left)⟩

theorem positiveLaurentCoeff_locally_bounded (b : ℕ) (hb : 0 < b) [NeZero (9*b)]
    {τ : ℂ} (hτ : 0 < τ.im)
    {R : ℂ → ℂ → ℂ} (hR : ∀ z, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ R p.1 p.2) (τ,z))
    (hEntire : ∀ᶠ t in 𝓝 τ, Differentiable ℂ (R t) ∧ Periodic (R t) 1)
    {B : ℝ} (hB : 1 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 τ, ∀ j : ℤ,
      ‖positiveLaurentCoeff 9 b t (periodicLaurentCoeff (R t)) j‖ * B^j.natAbs ≤ C := by
  obtain ⟨C, hC, hRbound⟩ := periodicLaurentCoeff_locally_bounded hR hEntire
    (show 1 < 2*B by linarith)
  let c₀ := Real.pi * (τ.im/2) / (9*b)
  have h₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let M := Real.exp ((Real.log B)^2 / (4*c₀))
  let A := ∑' j : ℤ, (1/2 : ℝ)^j.natAbs
  have hA : 0 ≤ A := tsum_nonneg fun _ ↦ by positivity
  refine ⟨M * (C*A), by dsimp [M]; positivity, ?_⟩
  have hNear : ∀ᶠ t in 𝓝 τ, τ.im/2 < t.im :=
    Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hEntire, hRbound, hNear] with t ht htBound htNear
  intro j
  have htpos : 0 < t.im := (by linarith : 0 < τ.im/2).trans htNear
  have hr := periodicLaurentCoeff_summable ht.1 ht.2
  have hcoeff := (positiveLaurentCoeff_spec (data t htpos) hb hr).1 B hB j
  have hb₀ : (0 : ℝ) < B := by linarith
  have hs := (rapid_summable hb₀ htBound).2
  have hcle : c₀ ≤ Real.pi * t.im / (9*b) := by dsimp [c₀]; gcongr
  have hM : Real.exp ((Real.log B)^2 / (4 * (Real.pi*t.im/(9*b)))) ≤ M := by
    change _ ≤ Real.exp ((Real.log B)^2 / (4*c₀))
    rw [Real.exp_le_exp]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
  exact hcoeff.trans (mul_le_mul hM hs (tsum_nonneg fun _ ↦ by positivity) (Real.exp_pos _).le)

theorem zeroLaurentCoeff_locally_bounded {τ : ℂ} (hτ : 0 < τ.im)
    {R : ℂ → ℂ → ℂ} (hR : ∀ z, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ R p.1 p.2) (τ,z))
    (hEntire : ∀ᶠ t in 𝓝 τ, Differentiable ℂ (R t) ∧ Periodic (R t) 1)
    {B : ℝ} (hB : 1 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 τ, ∀ j : ℤ,
      ‖zeroLaurentCoeff t (periodicLaurentCoeff (R t)) j‖ * B^j.natAbs ≤ C := by
  obtain ⟨C, hC, hRbound⟩ := periodicLaurentCoeff_locally_bounded hR hEntire hB
  let c := Real.pi * τ.im
  have hc : 0 < c := mul_pos Real.pi_pos hτ
  let δ := min (Real.exp c - 1) (1 - Real.exp (-c))
  have hδ : 0 < δ := spectral_gap_pos hc
  have hNear : ∀ᶠ t in 𝓝 τ, τ.im/2 < t.im :=
    Complex.continuous_im.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  refine ⟨C * δ⁻¹, by positivity, ?_⟩
  filter_upwards [hRbound, hNear] with t ht htNear
  intro j
  by_cases hj : j = 0
  · subst j
    simp [zeroLaurentCoeff]
    positivity
  · have hcle : c ≤ 2*Real.pi*t.im := by dsimp [c]; nlinarith [Real.pi_pos]
    have hgap := norm_spectral_gap_of_le t hc hcle hj
    rw [zeroLaurentCoeff, norm_div, div_eq_mul_inv, mul_right_comm]
    exact mul_le_mul (ht j) (inv_anti₀ hδ hgap) (by positivity) hC

/-- The explicit positive-degree solution is jointly analytic in the period and base point. -/
theorem positiveDeck_family_analyticAt (b : ℕ) (hb : 0 < b) [NeZero (9*b)]
    {S : Set ℂ} (hS : IsOpen S) (hUpper : ∀ t ∈ S, 0 < t.im) {R : ℂ → ℂ → ℂ}
    (hR : ∀ t ∈ S, ∀ z, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ R p.1 p.2) (t,z))
    (hEntire : ∀ t ∈ S, Differentiable ℂ (R t) ∧ Periodic (R t) 1) {τ z : ℂ} (hτ : τ ∈ S) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦
      laurentSum (positiveLaurentCoeff 9 b p.1 (periodicLaurentCoeff (R p.1)))
        (Complex.exp (kappa*p.2))) (τ,z) := by
  apply jointly_analyticAt_laurentSum (k := fun t ↦ positiveLaurentCoeff 9 b t
    (periodicLaurentCoeff (R t))) (z := z) hS hτ
  · intro j t ht
    exact positiveLaurentCoeff_analyticAt 9 b
      (periodicLaurentCoeff_analyticAt (hR t ht)
        (Filter.mem_of_superset (hS.mem_nhds ht) fun u hu ↦ (hEntire u hu).2)) j
  · intro B hB
    exact positiveLaurentCoeff_locally_bounded b hb (hUpper τ hτ) (hR τ hτ)
      (Filter.mem_of_superset (hS.mem_nhds hτ) hEntire) hB

/-- The explicit degree-zero solution is jointly analytic wherever the period remains
in the upper half-plane. Its zeroth Fourier coefficient is chosen to vanish. -/
theorem zeroDeck_family_analyticAt
    {S : Set ℂ} (hS : IsOpen S) (hUpper : ∀ t ∈ S, 0 < t.im) {R : ℂ → ℂ → ℂ}
    (hR : ∀ t ∈ S, ∀ z, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ R p.1 p.2) (t,z))
    (hEntire : ∀ t ∈ S, Differentiable ℂ (R t) ∧ Periodic (R t) 1) {τ z : ℂ} (hτ : τ ∈ S) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦
      laurentSum (zeroLaurentCoeff p.1 (periodicLaurentCoeff (R p.1)))
        (Complex.exp (kappa*p.2))) (τ,z) := by
  apply jointly_analyticAt_laurentSum (k := fun t ↦ zeroLaurentCoeff t (periodicLaurentCoeff (R t)))
    (z := z) hS hτ
  · intro j t ht
    exact zeroLaurentCoeff_analyticAt (hUpper t ht)
      (periodicLaurentCoeff_analyticAt (hR t ht)
        (Filter.mem_of_superset (hS.mem_nhds ht) fun u hu ↦ (hEntire u hu).2)) j
  · intro B hB
    exact zeroLaurentCoeff_locally_bounded (hUpper τ hτ) (hR τ hτ)
      (Filter.mem_of_superset (hS.mem_nhds hτ) hEntire) hB

end DegreeNine
