module

public import FormalNeighborhoods.Formal.Family.Laurent
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Analytic families of negative-degree deck equations

A jointly analytic family of forcing terms that satisfies the theta pairing conditions has a periodic solution jointly analytic near the parameter.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open LaurentDifference Filter Function MeasureTheory
open scoped Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]

private def deckGaussian (n m : ℕ) (τ : ℂ) (j : ℤ) : ℂ :=
  Complex.exp (kappa * τ * (j : ℂ)^2 / (2 * n * m))

private def negativePotential (n m : ℕ) [NeZero (n*m)] (τ : ℂ) (R : ℤ → ℂ) (j : ℤ) : ℂ :=
  let e := Int.divModEquiv (n*m) j
  leftTail (fun q ↦
    let l := residueIndex (n*m) e.2 q
    deckGaussian n m τ l * R l) e.1 / deckGaussian n m τ j

private theorem negativePotential_spec (d : Data) {m : ℕ} (hm : 0 < m) [NeZero (d.n*m)]
    {R : ℂ → ℂ} (eR : Differentiable ℂ R) (pR : Periodic R 1)
    (hOrth : ∀ f : ThetaPiece d m, (∫ x : ℝ in 0..1, R (x : ℂ) * f.val x) = 0) :
    let k := negativePotential d.n m d.τ (periodicLaurentCoeff R)
    let K (z : ℂ) := laurentSum k (Complex.exp (kappa*z))
    (Differentiable ℂ K ∧ Periodic K 1 ∧
      ∀ z, K z - d.factor (0,1) z ^ m * K (z+d.τ) = R z) ∧
    ∀ B, 1 < B → ∀ j, ‖k j‖ * B^j.natAbs ≤ ∑' l : ℤ, ‖periodicLaurentCoeff R l‖ * B^l.natAbs := by
  let r := periodicLaurentCoeff R
  let w := normalizingGaussian d m
  let e := Int.divModEquiv (d.n*m)
  have hr := periodicLaurentCoeff_summable eR pR
  obtain ⟨⟨A,K⟩, hK, _⟩ := split_degree_gaussian d m hm r (fun _ ↦ 0) hr
  have hA := degreeSplit_profile_eq_zero d hm eR pR hOrth hK
  let k := negativePotential d.n m d.τ r
  let Rr (i : Fin (d.n*m)) (p : ℤ) := w (residueIndex (d.n*m) i p) * r (residueIndex (d.n*m) i p)
  let Kr (i : Fin (d.n*m)) (p : ℤ) := -(w (residueIndex (d.n*m) i p) * K (residueIndex (d.n*m) i p))
  have hsR (i : Fin (d.n*m)) : Summable (Rr i) :=
    (summable_normalized hr (norm_normalizingGaussian_le_one d m)).comp_injective (residueIndex_injective _ _)
  have hsK (i : Fin (d.n*m)) : Summable (Kr i) :=
    ((summable_normalized hK.1 (norm_normalizingGaussian_le_one d m)).comp_injective
      (residueIndex_injective _ _)).neg
  have hrec (i : Fin (d.n*m)) (j : ℤ) : Kr i j - Kr i (j-1) = Rr i j := by
    have h := hK.2 i j
    simp only [hA, ite_self, zero_sub] at h
    change -(_ * _) - -(_ * _) = _
    change _ = -(Rr i j) at h
    dsimp only [Rr, w] at h ⊢
    linear_combination -h
  have hKleft (i : Fin (d.n*m)) (j : ℤ) : leftTail (Rr i) j = Kr i j := by
    refine leftTail_eq_of_difference (hsR i) (hrec i) (fun p ↦ ?_) j
    rw [← Nat.cofinite_eq_atTop]
    exact ((hsK i).comp_injective (i := fun l : ℕ ↦ p - (l : ℤ)) (by
      intro x y he
      change p - (x : ℤ) = p - (y : ℤ) at he
      omega)).tendsto_cofinite_zero
  have hKright (i : Fin (d.n*m)) (j : ℤ) : rightTail (Rr i) j = Kr i j := by
    refine rightTail_eq_of_difference (hsR i) (hrec i) (fun p ↦ ?_) j
    rw [← Nat.cofinite_eq_atTop]
    exact ((hsK i).comp_injective (i := fun l : ℕ ↦ p + (l : ℤ)) (by
      intro x y he
      change p + (x : ℤ) = p + (y : ℤ) at he
      omega)).tendsto_cofinite_zero
  have hLeft (i : Fin (d.n*m)) (j : ℤ) :
      k (residueIndex (d.n*m) i j) =
        leftTail (Rr i) j / w (residueIndex (d.n*m) i j) := by
    simp only [k, negativePotential, residueIndex, Equiv.apply_symm_apply]
    rfl
  have hke : k = -K := by
    funext p
    obtain ⟨⟨j, i⟩, rfl⟩ := e.symm.surjective p
    change k (residueIndex (d.n*m) i j) = _
    rw [hLeft, hKleft]
    simp only [Kr, neg_div, Pi.neg_apply]
    rw [mul_comm, mul_div_cancel_right₀ _ (normalizingGaussian_ne_zero _ _ _)]
    rfl
  have he (z : ℂ) : laurentSum k (Complex.exp (kappa*z)) =
      -laurentSum K (Complex.exp (kappa*z)) := by
    rw [hke]
    simp only [laurentSum, Pi.neg_apply, neg_mul, tsum_neg]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change Differentiable ℂ (fun z ↦ laurentSum k (Complex.exp (kappa*z)))
    simp_rw [he]
    exact (LaurentSummable.entire_periodic hK.1).1.neg
  · change Periodic (fun z ↦ laurentSum k (Complex.exp (kappa*z))) 1
    simp_rw [he]
    exact fun z ↦ congrArg Neg.neg ((LaurentSummable.entire_periodic hK.1).2 z)
  · intro z
    change laurentSum k (Complex.exp (kappa*z)) -
      d.factor (0,1) z ^ m * laurentSum k (Complex.exp (kappa*(z+d.τ))) = R z
    simp_rw [he]
    have hz := hK.function_equation hm hr z
    have hW : wallPart (d.n*m) w (fun _ ↦ 0) A = 0 := by
      funext j
      simp only [wallPart, hA, zero_div, ite_self, Pi.zero_apply]
    rw [hW, periodicLaurentCoeff_sum eR pR] at hz
    simp only [laurentSum, Pi.zero_apply, zero_mul, tsum_zero, zero_sub] at hz
    unfold laurentSum
    linear_combination -hz
  · intro B hB p
    obtain ⟨⟨j, i⟩, rfl⟩ := e.symm.surjective p
    let b := residueIndex (d.n*m) i j
    change ‖k b‖ * B^b.natAbs ≤ _
    rw [hLeft]
    have hw {q : ℤ} (hq : b.natAbs ≤ q.natAbs) : ‖w q‖ ≤ ‖w b‖ :=
      norm_normalizingGaussian_anti d m hq
    have hu₀ (q : ℤ) : 0 ≤ B^q.natAbs := by positivity
    have hu {q : ℤ} (hq : b.natAbs ≤ q.natAbs) : B^b.natAbs ≤ B^q.natAbs :=
      pow_le_pow_right₀ hB.le hq
    by_cases hj : b ≤ 0
    · have hleft (l : ℕ) : b.natAbs ≤ (residueIndex (d.n*m) i (j - (l : ℤ))).natAbs := by
        apply left_natAbs_le hj
        rw [residueIndex_left]
        exact sub_le_self _ (by positivity)
      exact norm_tsum_weighted_tail_le
        ((residueIndex_injective _ i).comp (by intro x y he; change j - (x : ℤ) = j - (y : ℤ) at he; omega))
        (normalizingGaussian_ne_zero d m b) hu₀ (fun l ↦ hw (hleft l)) (fun l ↦ hu (hleft l)) (hr B hB)
    · rw [hKleft, ← hKright i j]
      simp only [rightTail, neg_div, norm_neg]
      have hright (l : ℕ) : b.natAbs ≤ (residueIndex (d.n*m) i (j + (l : ℤ) + 1)).natAbs := by
        apply right_natAbs_le (le_of_not_ge hj)
        rw [residueIndex_right]
        exact le_add_of_nonneg_right (by positivity)
      exact norm_tsum_weighted_tail_le
        ((residueIndex_injective _ i).comp (by intro x y he; change j + (x : ℤ) + 1 = j + (y : ℤ) + 1 at he; omega))
        (normalizingGaussian_ne_zero d m b) hu₀ (fun l ↦ hw (hright l)) (fun l ↦ hu (hright l)) (hr B hB)

private theorem summable_geometric_natAbs : Summable (fun j : ℤ ↦ (1/2 : ℝ)^j.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  simpa using summable_geometric_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)

private theorem weighted_half_le {r : ℤ → ℂ} {B C : ℝ} (j : ℤ)
    (h : ‖r j‖ * (2*B)^j.natAbs ≤ C) :
    ‖r j‖ * B^j.natAbs ≤ C * (1/2 : ℝ)^j.natAbs := by
  rw [mul_pow, mul_left_comm, mul_comm ((2 : ℝ)^j.natAbs),
    ← le_div_iff₀ (by positivity : 0 < (2 : ℝ)^j.natAbs), div_eq_mul_inv, ← inv_pow] at h
  simpa only [one_div] using h

/-- Solve the negative-degree coboundary equation jointly analytically in the parameters and
in the base variable. On either Laurent tail the quotient of Gaussians has norm at most one. -/
theorem negativeDeck_family {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {U : Set P}
    (hu : IsOpen U) {τ : P → ℂ} (hτ : AnalyticOnNhd ℂ τ U)
    (ht : ∀ t ∈ U, 0 < (τ t).im) {R : P → ℂ → ℂ}
    (eR : AnalyticOnNhd ℂ (fun q : P × ℂ ↦ R q.1 q.2) (U ×ˢ Set.univ))
    (pR : ∀ t ∈ U, Periodic (R t) 1)
    (hOrth : ∀ t (hp : t ∈ U), ∀ f : ThetaPiece (⟨n,hn,τ t,ht t hp⟩ : Data) m,
      (∫ x : ℝ in 0..1, R t (x : ℂ) * f.val x) = 0) :
    ∃ K : P → ℂ → ℂ,
      AnalyticOnNhd ℂ (fun q : P × ℂ ↦ K q.1 q.2) (U ×ˢ Set.univ) ∧
      ∀ t (hp : t ∈ U), Differentiable ℂ (K t) ∧ Periodic (K t) 1 ∧
        ∀ z, K t z - (Data.factor ⟨n,hn,τ t,ht t hp⟩ (0,1) z)^m * K t (z+τ t) = R t z := by
  let : NeZero (n*m) := ⟨(Nat.mul_pos hn hm).ne'⟩
  let r (t : P) := periodicLaurentCoeff (R t)
  let k (t : P) := negativePotential n m (τ t) (r t)
  have eRt (t : P) (hp : t ∈ U) : Differentiable ℂ (R t) := fun z ↦
    ((eR (t,z) ⟨hp,Set.mem_univ _⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
  have hspec (t : P) (hp : t ∈ U) :=
    negativePotential_spec (⟨n,hn,τ t,ht t hp⟩ : Data) hm (eRt t hp) (pR t hp) (hOrth t hp)
  have hr (j : ℤ) : AnalyticOnNhd ℂ (fun t ↦ r t j) U := fun t hp ↦
    periodicLaurentCoeff_analyticAt (fun z ↦ eR (t,z) ⟨hp,Set.mem_univ _⟩)
      (Filter.mem_of_superset (hu.mem_nhds hp) fun s hs ↦ pR s hs) j
  have hbound (t : P) (hp : t ∈ U) {B : ℝ} (hB : 1 < B) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝 t, ∀ j, ‖r s j‖ * B^j.natAbs ≤ C :=
    periodicLaurentCoeff_locally_bounded (fun z ↦ eR (t,z) ⟨hp,Set.mem_univ _⟩)
      (Filter.mem_of_superset (hu.mem_nhds hp) fun s hs ↦ ⟨eRt s hs,pR s hs⟩) hB
  have hw (j : ℤ) : AnalyticOnNhd ℂ (fun t ↦ deckGaussian n m (τ t) j) U := by
    intro t hp
    have ht := hτ t hp
    unfold deckGaussian
    fun_prop
  have hk (j : ℤ) : AnalyticOnNhd ℂ (fun t ↦ k t j) U := by
    intro t hp
    obtain ⟨C,hC,hCB⟩ := hbound t hp (show 1 < (2 : ℝ) by norm_num)
    obtain ⟨O,hOsub,hOopen,hOmem⟩ := mem_nhds_iff.mp hCB
    let e := Int.divModEquiv (n*m) j
    let I (l : ℕ) := residueIndex (n*m) e.2 (e.1 - (l : ℤ))
    have hI : Injective I := (residueIndex_injective _ _).comp (by
      intro x y he
      change e.1 - (x : ℤ) = e.1 - (y : ℤ) at he
      omega)
    have hgeom := (summable_geometric_natAbs.mul_left C).comp_injective hI
    let F (l : ℕ) (s : P) := deckGaussian n m (τ s) (I l) * r s (I l)
    have hF (l : ℕ) : AnalyticOnNhd ℂ (F l) (U ∩ O) := fun s hs ↦
      (hw (I l) s hs.1).mul (hr (I l) s hs.1)
    have hFu (l : ℕ) (s : P) (hs : s ∈ U ∩ O) :
        ‖F l s‖ ≤ C * (1/2 : ℝ)^(I l).natAbs := by
      have hh := weighted_half_le (B := 1) (I l) (by simpa only [mul_one] using hOsub hs.2 (I l))
      simp only [one_pow, mul_one] at hh
      change ‖deckGaussian n m (τ s) (I l) * r s (I l)‖ ≤ _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_normalizingGaussian_le_one
        ⟨n,hn,τ s,ht s hs.1⟩ m (I l))).trans hh
    exact (analyticAt_tsum_on (hu.inter hOopen) ⟨hp,hOmem⟩ hgeom hF hFu).div
      (hw j t hp) (Complex.exp_ne_zero _)
  let K (t : P) (z : ℂ) := laurentSum (k t) (Complex.exp (kappa*z))
  refine ⟨K, ?_, fun t hp ↦ (hspec t hp).1⟩
  intro q hq
  apply jointly_analyticAt_laurentSum hu hq.1 hk
  intro B hB
  obtain ⟨C,hC,hCB⟩ := hbound q.1 hq.1 (show 1 < 2*B by linarith)
  refine ⟨C * ∑' j : ℤ, (1/2 : ℝ)^j.natAbs, mul_nonneg hC (tsum_nonneg fun _ ↦ by positivity), ?_⟩
  filter_upwards [hCB, hu.mem_nhds hq.1] with s hCbound hs
  intro j
  refine ((hspec s hs).2 B hB j).trans ?_
  have hsum : Summable (fun l : ℤ ↦ ‖r s l‖ * B^l.natAbs) :=
    (periodicLaurentCoeff_summable (eRt s hs) (pR s hs)) B hB
  exact (hsum.tsum_le_tsum (fun l ↦ weighted_half_le l (hCbound l))
    (summable_geometric_natAbs.mul_left C)).trans_eq tsum_mul_left

end FormalNeighborhoods
