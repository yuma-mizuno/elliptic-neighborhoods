module

public import FormalNeighborhoods.Formal.Taylor

/-!
# Local inverses for formal substitution

With identity leading base coordinate and nonvanishing leading normal multiplier, substitution by a chart is invertible on series with coefficients holomorphic on the given open set.
-/

public section
noncomputable section

namespace FormalNeighborhoods.Series

open PowerSeries Filter Set WallConstantTerm
open scoped Topology

private theorem hol_monomial {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (n : ℕ) : hol U (monomial n f) := by
  intro k
  rw [coeff_monomial]
  split
  · exact hf
  · exact differentiableOn_const (c := (0 : ℂ))

private theorem hol_add {U : Set ℂ} {F G : Series} (hF : hol U F) (hG : hol U G) :
    hol U (F + G) := fun j ↦ by
  rw [map_add]
  exact (hF j).add (hG j)

/-- Taylor pullback in coordinates with identity boundary map and invertible linear
transverse coefficient admits a local triangular inverse. -/
theorem exists_hol_pull_eq {U : Set ℂ} {Z V Q : Series}
    (hU : IsOpen U) (hZ : hol U Z) (hV : hol U V) (hQ : hol U Q)
    (hZ₀ : ∀ z ∈ U, coeff 0 Z z = z) (hV₀ : ∀ z ∈ U, coeff 0 V z = 0)
    (hV₁ : ∀ z ∈ U, coeff 1 V z ≠ 0) :
    ∃ F : Series, hol U F ∧ sameOn U (pull Z V F) Q := by
  let correction (n : ℕ) (F : Series) (z : ℂ) :=
    (coeff n Q z - coeff n (pull Z V F) z) / (coeff 1 V z) ^ n
  let approx : ℕ → Series := Nat.rec 0 fun n F ↦ F + monomial n (correction n F)
  have hagree (n) : AgreeBelow n (approx (n + 1)) (approx n) := by
    intro k hk
    change coeff k (approx n + monomial n (correction n (approx n))) = _
    rw [map_add, coeff_monomial, ite_eq_right (show k ≠ n by omega), add_zero]
  have hcorr {F : Series} (hF : hol U F) (n : ℕ) : DifferentiableOn ℂ (correction n F) U := by
    intro z hz
    have hQ' := (hQ n).analyticAt (hU.mem_nhds hz)
    have hP := analytic_coeff_pull (F := F)
      (fun j ↦ (hZ j).analyticAt (hU.mem_nhds hz))
      (fun j ↦ (hV j).analyticAt (hU.mem_nhds hz))
      (fun j ↦ by rw [hZ₀ z hz]; exact (hF j).analyticAt (hU.mem_nhds hz)) n
    exact ((hQ'.sub hP).div (((hV 1).analyticAt (hU.mem_nhds hz)).pow n)
      (pow_ne_zero n (hV₁ z hz))).differentiableAt.differentiableWithinAt
  have ha (n : ℕ) : hol U (approx n) := by
    induction n with
    | zero =>
        intro j
        change DifferentiableOn ℂ (coeff j (0 : Series)) U
        simp
    | succ n ih => exact hol_add ih (hol_monomial (hcorr ih n) n)
  have he (n : ℕ) : ∀ z ∈ U, ∀ k < n, coeff k (pull Z V (approx n)) z = coeff k Q z := by
    induction n with
    | zero => intro z hz k hk; omega
    | succ n ih =>
        intro z hz k hk
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkn | rfl
        · rw [coeff_pull_congr (G := approx n) (fun j hj ↦
            Eventually.of_forall (congrFun (hagree n j (hj.trans_lt hkn))))]
          exact ih z hz k hkn
        · have hM := hol_monomial (hcorr (ha k) k) k
          have hA := pull_add_at (Z := Z) (V := V) (F := approx k)
            (G := monomial k (correction k (approx k))) (z := z)
            (fun j ↦ by rw [hZ₀ z hz]; exact (ha k j).analyticAt (hU.mem_nhds hz))
            (fun j ↦ by rw [hZ₀ z hz]; exact (hM j).analyticAt (hU.mem_nhds hz)) k
          have hvan : ∀ j < k,
              coeff j (monomial k (correction k (approx k))) =ᶠ[𝓝 (coeff 0 Z z)] 0 := by
            intro j hj
            simp [coeff_monomial, show j ≠ k by omega]
          change coeff k (pull Z V (approx k + monomial k (correction k (approx k)))) z = _
          rw [hA, map_add, Pi.add_apply, coeff_pull_of_vanish (hV₀ z hz) k hvan,
            coeff_monomial, ite_eq_left rfl, hZ₀ z hz]
          dsimp [correction]
          rw [div_mul_cancel₀ _ (pow_ne_zero _ (hV₁ z hz))]
          ring
  refine ⟨assemble approx, ?_, ?_⟩
  · intro j
    rw [assemble_spec approx hagree (j + 1) j (Nat.lt_succ_self j)]
    exact ha (j + 1) j
  · intro z hz j
    rw [coeff_pull_congr (G := approx (j + 1)) (fun k hk ↦
      Eventually.of_forall (congrFun (assemble_spec approx hagree (j+1) k (Nat.lt_succ_of_le hk))))]
    exact he (j + 1) z hz j (Nat.lt_succ_self j)

/-- The pullback also detects coefficient equality on its coordinate open set. -/
theorem sameOn_of_pull_sameOn {U : Set ℂ} {Z V F G : Series}
    (hU : IsOpen U) (hF : hol U F) (hG : hol U G)
    (hZ₀ : ∀ z ∈ U, coeff 0 Z z = z) (hV₀ : ∀ z ∈ U, coeff 0 V z = 0)
    (hV₁ : ∀ z ∈ U, coeff 1 V z ≠ 0)
    (he : sameOn U (pull Z V F) (pull Z V G)) : sameOn U F G := by
  suffices hh : ∀ n z, z ∈ U → coeff n F z = coeff n G z from fun z hz n ↦ hh n z hz
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro z hz
      have hFG (j : ℕ) : AnalyticAt ℂ (coeff j (F - G)) z := by
        rw [map_sub]
        exact ((hF j).analyticAt (hU.mem_nhds hz)).sub ((hG j).analyticAt (hU.mem_nhds hz))
      have ha := pull_add_at (Z := Z) (V := V) (F := F - G) (G := G) (z := z)
        (fun j ↦ by rw [hZ₀ z hz]; exact hFG j)
        (fun j ↦ by rw [hZ₀ z hz]; exact (hG j).analyticAt (hU.mem_nhds hz)) n
      rw [sub_add_cancel, map_add, Pi.add_apply, he z hz n, eq_comm, add_eq_right] at ha
      have hvan : ∀ j < n, coeff j (F - G) =ᶠ[𝓝 (coeff 0 Z z)] 0 := by
        intro j hj
        rw [hZ₀ z hz]
        exact (hU.eventually_mem hz).mono fun w hw ↦ by
          simp [ih j hj w hw]
      rw [coeff_pull_of_vanish (hV₀ z hz) n hvan, mul_eq_zero] at ha
      have hh := ha.resolve_right (pow_ne_zero _ (hV₁ z hz))
      rw [hZ₀ z hz, map_sub, Pi.sub_apply, sub_eq_zero] at hh
      exact hh

end FormalNeighborhoods.Series
