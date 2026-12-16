module

public import FormalNeighborhoods.Polar.Deck.Difference
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Complex.Periodic

/-!
# Positive-degree deck equations

Gaussian normalization reduces the deck equation to a recurrence on each residue class. For positive degree this gives a periodic entire solution for any periodic entire forcing term.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.LaurentDifference

open Function

/-- The discrete primitive for the negative forward difference on the integers, normalized to
vanish at zero. -/
def backwardsSum {R : Type*} [AddCommGroup R] (r : ℤ → R) : ℤ → R
  | .ofNat n => -(∑ l ∈ Finset.range n, r (l : ℤ))
  | .negSucc n => ∑ l ∈ Finset.range (n+1), r (-(l : ℤ) - 1)

@[simp] theorem backwardsSum_zero {R : Type*} [AddCommGroup R] (r : ℤ → R) :
    backwardsSum r 0 = 0 := by simp [backwardsSum]

/-- The negative forward difference recovers the summand at every integer. -/
theorem backwardsSum_sub_next {R : Type*} [AddCommGroup R] (r : ℤ → R) (j : ℤ) :
    backwardsSum r j - backwardsSum r (j+1) = r j := by
  cases j with
  | ofNat n =>
    change -(∑ l ∈ Finset.range n, r (l : ℤ)) - -(∑ l ∈ Finset.range (n+1), r (l : ℤ)) = r n
    rw [Finset.sum_range_succ]
    abel
  | negSucc n =>
    cases n with
    | zero =>
      change (∑ l ∈ Finset.range 1, r (-(l : ℤ) - 1)) - -(∑ l ∈ Finset.range 0, r (l : ℤ)) =
        r (Int.negSucc 0)
      simp
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      change (∑ l ∈ Finset.range (n+1+1), r (-(l : ℤ) - 1)) -
        (∑ l ∈ Finset.range (n+1), r (-(l : ℤ) - 1)) = r (Int.negSucc (n+1))
      rw [Finset.sum_range_succ, add_sub_cancel_left]
      congr 1

private theorem residueIndex_next (n : ℕ) [NeZero n] (i : Fin n) (j : ℤ) :
    residueIndex n i (j+1) = residueIndex n i j + n := by
  simp only [residueIndex, Int.divModEquiv_symm_apply]
  ring

private theorem gaussian_ratio_weight (d : Data) {b : ℕ} (hb : 0 < b) {B : ℝ} (hB : 1 < B)
    {j k : ℤ} (hjk : k.natAbs ≤ j.natAbs) :
    ‖normalizingGaussian d b j‖ / ‖normalizingGaussian d b k‖ * B ^ j.natAbs ≤
      Real.exp ((Real.log B)^2 / (4 * (Real.pi * d.τ.im / (d.n*b)))) * B ^ k.natAbs := by
  let c : ℝ := Real.pi * d.τ.im / (d.n*b)
  have hc : 0 < c := div_pos (mul_pos Real.pi_pos d.hτ)
    (mul_pos (by exact_mod_cast d.hn) (by exact_mod_cast hb))
  have hBp : 0 < B := by linarith
  have hpow (j : ℕ) : B^j = Real.exp (j * Real.log B) := by
    rw [Real.exp_natCast_mul, Real.exp_log hBp]
  have hsquare (p : ℤ) : (p : ℝ)^2 = (p.natAbs : ℝ)^2 := by
    by_cases hp : 0 ≤ p
    · have h := congrArg (fun k : ℤ ↦ (k : ℝ)) (Int.ofNat_natAbs_of_nonneg hp)
      simp only [Int.cast_natCast] at h
      rw [h]
    · have h := congrArg (fun k : ℤ ↦ (k : ℝ)) (Int.ofNat_natAbs_of_nonpos (not_le.mp hp).le)
      simp only [Int.cast_natCast, Int.cast_neg] at h
      rw [h, neg_sq]
  rw [norm_normalizingGaussian, norm_normalizingGaussian, hsquare, hsquare,
    ← Real.exp_sub, hpow, hpow, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  change -c * (j.natAbs : ℝ)^2 - -c * (k.natAbs : ℝ)^2 + (j.natAbs : ℝ) * Real.log B ≤
    (Real.log B)^2 / (4*c) + (k.natAbs : ℝ) * Real.log B
  have hcast : (k.natAbs : ℝ) ≤ j.natAbs := by exact_mod_cast hjk
  have hpos : 0 ≤ (k.natAbs : ℝ) := Nat.cast_nonneg _
  have hprod := mul_nonneg (mul_nonneg hc.le hpos) (sub_nonneg.mpr hcast)
  have hs := sq_nonneg (2*c*((j.natAbs : ℝ) - k.natAbs) - Real.log B)
  rw [← sub_le_iff_le_add]
  apply (le_div_iff₀ (show 0 < 4*c by positivity)).mpr
  nlinarith [mul_nonneg hc.le hprod]

/-- The Gaussian factor used to remove the exponential multipliers from the positive-degree deck
recurrence. -/
def gaussianWeight (n b : ℕ) (τ : ℂ) (j : ℤ) : ℂ :=
  Complex.exp (kappa * τ * (j : ℂ)^2 / (2 * n * b))

/-- Polynomial-length sums solve the normalized difference equation on each
Laurent residue class, with its coordinate at the nonnegative representative set to zero. -/
def positiveLaurentCoeff (n b : ℕ) [NeZero (n*b)] (τ : ℂ) (r : ℤ → ℂ) (p : ℤ) : ℂ :=
  let e := Int.divModEquiv (n*b)
  let w := gaussianWeight n b τ
  let ρ (i : Fin (n*b)) (j : ℤ) := r (residueIndex (n*b) i j) / w (residueIndex (n*b) i j)
  w p * backwardsSum (ρ (e p).2) (e p).1

theorem positiveLaurentCoeff_spec (d : Data) {b : ℕ} (hb : 0 < b) [NeZero (d.n*b)]
    {r : ℤ → ℂ} (hr : LaurentSummable r) :
    let k := positiveLaurentCoeff d.n b d.τ r
    (∀ B : ℝ, 1 < B → ∀ p : ℤ, ‖k p‖ * B^p.natAbs ≤
      Real.exp ((Real.log B)^2 / (4 * (Real.pi * d.τ.im / (d.n*b)))) *
        ∑' j : ℤ, ‖r j‖ * B^j.natAbs) ∧
      ∀ p : ℤ, k p / normalizingGaussian d b p -
        k (p + (d.n*b : ℕ)) / normalizingGaussian d b (p + (d.n*b : ℕ)) =
          r p / normalizingGaussian d b p := by
  let n := d.n*b
  let e := Int.divModEquiv n
  let w := normalizingGaussian d b
  let ρ (i : Fin n) (j : ℤ) := r (residueIndex n i j) / w (residueIndex n i j)
  let k (p : ℤ) := w p * backwardsSum (ρ (e p).2) (e p).1
  have hk (i : Fin n) (j : ℤ) :
      k (residueIndex n i j) = w (residueIndex n i j) * backwardsSum (ρ i) j := by
    simp only [k, e, residueIndex, Equiv.apply_symm_apply]
  constructor
  · intro B hB p
    let C := Real.exp ((Real.log B)^2 / (4 * (Real.pi * d.τ.im / (d.n*b))))
    have hC : 0 ≤ C := (Real.exp_pos _).le
    let g (j : ℤ) := ‖r j‖ * B ^ j.natAbs
    have hg₀ (j : ℤ) : 0 ≤ g j := by
      dsimp [g]
      positivity
    have hgsum : Summable g := hr B hB
    obtain ⟨⟨j, i⟩, rfl⟩ := e.symm.surjective p
    change ‖k (residueIndex n i j)‖ * B ^ (residueIndex n i j).natAbs ≤ _
    rw [hk]
    let p := residueIndex n i j
    change ‖w p * backwardsSum (ρ i) j‖ * B ^ p.natAbs ≤ _
    have hterm (q : ℤ) (hq : (residueIndex n i q).natAbs ≤ p.natAbs) :
        ‖w p‖ * ‖ρ i q‖ * B ^ p.natAbs ≤ C * g (residueIndex n i q) := by
      have he := gaussian_ratio_weight d hb hB hq
      dsimp [w, ρ, g, C] at *
      rw [norm_div]
      calc
        _ = (‖normalizingGaussian d b p‖ / ‖normalizingGaussian d b (residueIndex n i q)‖ *
            B^p.natAbs) * ‖r (residueIndex n i q)‖ := by ring
        _ ≤ _ := by convert mul_le_mul_of_nonneg_right he (norm_nonneg _) using 1; ring
    have hsum (Q : ℕ → ℤ) (N : ℕ) (hinj : Injective Q)
        (habs : ∀ l ∈ Finset.range N, (residueIndex n i (Q l)).natAbs ≤ p.natAbs) :
        ‖w p‖ * ‖∑ l ∈ Finset.range N, ρ i (Q l)‖ * B^p.natAbs ≤ C * ∑' j : ℤ, g j := by
      calc
        _ ≤ ‖w p‖ * (∑ l ∈ Finset.range N, ‖ρ i (Q l)‖) * B^p.natAbs :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)) (by positivity)
        _ = ∑ l ∈ Finset.range N, ‖w p‖ * ‖ρ i (Q l)‖ * B^p.natAbs := by
          rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ ∑ l ∈ Finset.range N, C * g (residueIndex n i (Q l)) :=
          Finset.sum_le_sum fun l hl ↦ hterm (Q l) (habs l hl)
        _ = C * ∑ q ∈ (Finset.range N).image (residueIndex n i ∘ Q), g q := by
          rw [Finset.mul_sum, Finset.sum_image]
          · rfl
          · intro u _ v _ h
            exact hinj (congrArg Prod.fst ((Int.divModEquiv n).symm.injective h))
        _ ≤ _ := mul_le_mul_of_nonneg_left (hgsum.sum_le_tsum _ (fun j _ ↦ hg₀ j)) hC
    rw [norm_mul]
    cases j with
    | ofNat j =>
      simp only [backwardsSum, norm_neg]
      refine hsum (fun l : ℕ ↦ (l : ℤ)) j (fun _ _ h ↦ Int.ofNat.inj h) fun l hl ↦ ?_
      have hl' : l < j := Finset.mem_range.mp hl
      simp only [p, residueIndex, Int.divModEquiv_symm_apply]
      have hj₀ : (0 : ℤ) ≤ (j : ℤ) * n + i.val := by positivity
      have hl₀ : (0 : ℤ) ≤ (l : ℤ) * n + i.val := by positivity
      have he : (l : ℤ) * n + i.val ≤ (j : ℤ) * n + i.val := by gcongr
      exact_mod_cast (by rwa [Int.ofNat_natAbs_of_nonneg hl₀, Int.ofNat_natAbs_of_nonneg hj₀] :
        ((((l : ℤ) * n + i.val).natAbs : ℤ) ≤ ((j : ℤ) * n + i.val).natAbs))
    | negSucc j =>
      simp only [backwardsSum]
      refine hsum (fun l : ℕ ↦ -(l : ℤ)-1) (j+1) (fun u v huv ↦ ?_) fun l hl ↦ ?_
      · change -(u : ℤ)-1 = -(v : ℤ)-1 at huv
        omega
      have hl' : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hi : (i.val : ℤ) < n := by exact_mod_cast i.isLt
      have hN : (0 : ℤ) ≤ n := by positivity
      have hj : Int.negSucc j = -(j : ℤ)-1 := by omega
      have hp₀ : p ≤ 0 := by
        simp only [p, residueIndex, Int.divModEquiv_symm_apply, hj]
        nlinarith
      have hq₀ : residueIndex n i (-(l : ℤ)-1) ≤ 0 := by
        simp only [residueIndex, Int.divModEquiv_symm_apply]
        nlinarith
      have hep : p ≤ residueIndex n i (-(l : ℤ)-1) := by
        simp only [p, residueIndex, Int.divModEquiv_symm_apply, hj]
        have hle : -(j : ℤ)-1 ≤ -(l : ℤ)-1 := by omega
        exact add_le_add_left (mul_le_mul_of_nonneg_right hle hN) _
      exact_mod_cast (by rwa [Int.ofNat_natAbs_of_nonpos hq₀, Int.ofNat_natAbs_of_nonpos hp₀,
        neg_le_neg_iff] :
        (((residueIndex n i (-(l : ℤ)-1)).natAbs : ℤ) ≤ p.natAbs))
  · intro p
    obtain ⟨⟨j, i⟩, rfl⟩ := e.symm.surjective p
    change k (residueIndex n i j) / w (residueIndex n i j) -
      k (residueIndex n i j + n) / w (residueIndex n i j + n) = ρ i j
    rw [← residueIndex_next, hk, hk, mul_div_cancel_left₀ _ (normalizingGaussian_ne_zero _ _ _),
      mul_div_cancel_left₀ _ (normalizingGaussian_ne_zero _ _ _), backwardsSum_sub_next]

private def positiveDeckCoeff (d : Data) (b : ℕ) (r : ℤ → ℂ) (j : ℤ) : ℂ :=
  Complex.exp (-(kappa * d.τ) * ((j : ℂ) + (d.n*b : ℂ) / 2)) * r (j + (d.n*b : ℕ))

private theorem positiveDeck_term (d : Data) (b : ℕ) (r : ℤ → ℂ) (z : ℂ) (j : ℤ) :
    positiveDeckCoeff d b r (j - (d.n*b : ℕ)) *
        Complex.exp (kappa * z) ^ (-(j - (d.n*b : ℕ))) =
      (d.factor (0, 1) z)⁻¹ ^ b * (r j * Complex.exp (kappa * (z + d.τ)) ^ (-j)) := by
  rw [positiveDeckCoeff, sub_add_cancel, ← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul,
    Data.factor, TauCeti.thetaFactor_zero_one, inv_pow, ← Complex.exp_natCast_mul, ← Complex.exp_neg]
  simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Complex.ofReal_zero, mul_zero,
    zero_sub]
  push_cast
  conv_lhs => rw [mul_assoc, mul_comm (r j), ← mul_assoc, ← Complex.exp_add]
  conv_rhs => rw [mul_comm (r j), ← mul_assoc, ← Complex.exp_add]
  congr 2
  unfold kappa
  ring

private theorem hasSum_positiveDeck (d : Data) (b : ℕ) {r : ℤ → ℂ}
    (hr : LaurentSummable r) (z : ℂ) :
    HasSum (fun j : ℤ ↦ positiveDeckCoeff d b r j * Complex.exp (kappa * z) ^ (-j))
      ((d.factor (0, 1) z)⁻¹ ^ b * laurentSum r (Complex.exp (kappa * (z + d.τ)))) := by
  have h := (hr.summable_at (Complex.exp_ne_zero (kappa * (z + d.τ)))).hasSum.mul_left
    ((d.factor (0, 1) z)⁻¹ ^ b)
  apply (Equiv.addRight (-(d.n*b : ℕ) : ℤ) : ℤ ≃ ℤ).hasSum_iff.mp
  exact h.congr_fun fun j ↦ positiveDeck_term d b r z j

theorem positiveDeck_series_spec (d : Data) {b : ℕ} (hb : 0 < b) [NeZero (d.n*b)] {R : ℂ → ℂ}
    (hR : Differentiable ℂ R) (pR : Periodic R 1) :
    let G (z : ℂ) := laurentSum (positiveLaurentCoeff d.n b d.τ (periodicLaurentCoeff R))
      (Complex.exp (kappa * z))
    Differentiable ℂ G ∧ Periodic G 1 ∧
      ∀ z, G z - (d.factor (0, 1) z)⁻¹ ^ b * G (z+d.τ) = R z := by
  let r := periodicLaurentCoeff R
  have hr : LaurentSummable r := periodicLaurentCoeff_summable hR pR
  let k := positiveLaurentCoeff d.n b d.τ r
  obtain ⟨hbound, hdiff⟩ := positiveLaurentCoeff_spec d hb hr
  have hk : LaurentSummable k :=
    laurentSummable_of_weighted_bounds fun B hB ↦
      ⟨_, fun p ↦ hbound B hB p⟩
  have hcoef (p : ℤ) : k p - positiveDeckCoeff d b k p = r p := by
    have hw := normalizingGaussian_shift d hb p
    have hdiv :
        positiveDeckCoeff d b k p / normalizingGaussian d b p =
          k (p + (d.n*b : ℕ)) / normalizingGaussian d b (p + (d.n*b : ℕ)) := by
      rw [positiveDeckCoeff, ← hw]
      have ha := Complex.exp_ne_zero (-(kappa * d.τ) * ((p : ℂ) + (d.n*b : ℂ) / 2))
      have hw₀ := normalizingGaussian_ne_zero d b (p + (d.n*b : ℕ))
      field_simp
    have he := hdiff p
    rw [← hdiv, ← sub_div, div_left_inj₀ (normalizingGaussian_ne_zero _ _ _)] at he
    exact he
  have hG := LaurentSummable.entire_periodic hk
  refine ⟨hG.1, hG.2, fun z ↦ ?_⟩
  have hz := Complex.exp_ne_zero (kappa * z)
  have hx := (hk.summable_at hz).hasSum.sub (hasSum_positiveDeck d b hk z)
  have hrz := (hr.summable_at hz).hasSum
  change HasSum _ (laurentSum (periodicLaurentCoeff R) (Complex.exp (kappa * z))) at hrz
  rw [periodicLaurentCoeff_sum hR pR] at hrz
  apply (hx.congr_fun ?_).unique hrz
  intro j
  rw [← sub_mul, hcoef]

/-- In positive degree every periodic entire inhomogeneity has a solution. -/
theorem positiveDeck_solvable (d : Data) {b : ℕ} (hb : 0 < b) {R : ℂ → ℂ}
    (hR : Differentiable ℂ R) (pR : Periodic R 1) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ Periodic G 1 ∧
      ∀ z, G z - (d.factor (0, 1) z)⁻¹ ^ b * G (z+d.τ) = R z := by
  let : NeZero (d.n*b) := ⟨(Nat.mul_pos d.hn hb).ne'⟩
  exact ⟨_, positiveDeck_series_spec d hb hR pR⟩

end FormalNeighborhoods.LaurentDifference
