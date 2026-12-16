module

public import FormalNeighborhoods.Polar.Entire

/-!
# Deck transport of polar flows

A deck translation intertwines the polar Hamiltonian derivation and its flow. On an individual wall it shifts the slope by the degree of the normal bundle.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

variable {d : Data}

private def deckWeight (d : Data) (a j : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-kappa * d.n * ((j : ℂ) - a) * (z + d.τ / 2))

private theorem coeff_deckNumerator (d : Data) (a : ℕ) (F : Series) (j : ℕ) (z : ℂ) :
    coeff j (deckNumerator d a F) z = deckWeight d a j z * coeff j F (z + d.τ) := by
  rw [coeff_mk, deckWeight, Data.factor, TauCeti.thetaFactor_zero_one, ← Complex.exp_neg,
    ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 2
  simp only [kappa, Complex.ofReal_zero, mul_zero, zero_sub, Int.cast_natCast]
  ring

private theorem poleDerivative_deckNumerator (a j : ℕ) {F : Series} (eF : Entire F) (z : ℂ) :
    poleDerivative (coeff j (deckNumerator d a F)) z =
      deckWeight d a j z * (poleDerivative (coeff j F) (z + d.τ) -
        (d.n : ℂ) * ((j : ℂ) - a) * coeff j F (z + d.τ)) := by
  have hShift : HasDerivAt (fun w : ℂ ↦ w + d.τ) 1 z := (hasDerivAt_id z).add_const _
  have hf := (eF j (z + d.τ)).differentiableAt.hasDerivAt.comp z hShift
  have hWeight : HasDerivAt (deckWeight d a j)
      (-kappa * d.n * ((j : ℂ) - a) * deckWeight d a j z) z := by
    unfold deckWeight
    simpa only [id_eq, mul_one, mul_comm (Complex.exp _)] using
      ((hasDerivAt_id z).add_const (d.τ / 2) |>.const_mul (-kappa * d.n * ((j : ℂ) - a)) |>.cexp)
  have hFun : coeff j (deckNumerator d a F) = fun w ↦ deckWeight d a j w * coeff j F (w + d.τ) :=
    funext (coeff_deckNumerator d a F j)
  have hMul : HasDerivAt (fun w ↦ deckWeight d a j w * coeff j F (w + d.τ))
      ((-kappa * d.n * ((j : ℂ) - a) * deckWeight d a j z) * coeff j F (z + d.τ) +
        deckWeight d a j z * (deriv (coeff j F) (z + d.τ) * 1)) z := hWeight.mul hf
  rw [poleDerivative, hFun, hMul.deriv]
  simp only [mul_one, poleDerivative]
  have hk : kappa ≠ 0 := by
    unfold kappa
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp
  ring

theorem coeff_ad_apply (a m : ℕ) (B F : Series) (z : ℂ) :
    coeff m (ad poleDerivative a B F) z =
      ∑ p ∈ Finset.antidiagonal m, ((p.1 : ℂ) * coeff p.1 B z * poleDerivative (coeff p.2 F) z -
        poleDerivative (coeff p.1 B) z * ((p.2 : ℂ) - a) * coeff p.2 F z) := by
  simp only [ad, map_sub, coeff_mul, Pi.sub_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_euler, coeff_euler, liftCoeff, liftCoeff, coeff_mk, coeff_mk, map_nsmul]
  simp only [Pi.mul_apply, Pi.natCast_apply, Pi.sub_apply, nsmul_eq_mul]
  ring

private theorem deckWeight_add (a i j : ℕ) (z : ℂ) :
    deckWeight d 0 i z * deckWeight d a j z = deckWeight d a (i + j) z := by
  rw [deckWeight, deckWeight, deckWeight, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem deckNumerator_ad (a : ℕ) {B F : Series} (eB : Entire B) (eF : Entire F) :
    deckNumerator d a (ad poleDerivative a B F) =
      ad poleDerivative a (deckNumerator d 0 B) (deckNumerator d a F) := by
  ext m z
  rw [coeff_deckNumerator, coeff_ad_apply, coeff_ad_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [coeff_deckNumerator, poleDerivative_deckNumerator a p.2 eF,
    poleDerivative_deckNumerator 0 p.1 eB]
  rw [← Finset.mem_antidiagonal.mp hp, ← deckWeight_add]
  push_cast
  ring

/-- Deck translation of a polar flow is the flow of the transported Hamiltonian applied to the
translated numerator. -/
theorem deckNumerator_poleFlow (a : ℕ) {B F : Series} (eB : Entire B) (eF : Entire F) :
    deckNumerator d a (poleFlow a B F) =
      poleFlow a (deckNumerator d 0 B) (deckNumerator d a F) := by
  have hEntire (i : ℕ) : Entire ((ad poleDerivative a B)^[i] F) := by
    induction i with
    | zero => exact eF
    | succ i ih => rw [Function.iterate_succ_apply']; exact eB.adPole ih a
  have hIter (i : ℕ) : deckNumerator d a ((ad poleDerivative a B)^[i] F) =
      (ad poleDerivative a (deckNumerator d 0 B))^[i] (deckNumerator d a F) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [Function.iterate_succ_apply', deckNumerator_ad a eB (hEntire i), ih]
  ext j z
  change coeff j (deckNumerator d a (flow poleDerivative a B F)) z =
    coeff j (flow poleDerivative a (deckNumerator d 0 B) (deckNumerator d a F)) z
  simp only [coeff_deckNumerator, coeff_flow, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, ← hIter, coeff_deckNumerator, Algebra.smul_def]
  ring

theorem deckNumerator_wall (h : Walls d) (s : ℚ) : deckNumerator d 0 (wall h s) = wall h (s + d.n) := by
  ext m z
  rw [coeff_deckNumerator, wall, wall, coeff_mk, coeff_mk, deckWeight]
  have hfloor : ⌊(s + (d.n : ℚ)) * m⌋ = ⌊s * m⌋ + ((d.n * m : ℕ) : ℤ) := by
    rw [add_mul]
    simpa only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul] using
      Int.floor_add_intCast (s * (m : ℚ)) ((d.n * m : ℕ) : ℤ)
  have hActive : ((↑⌊(s + (d.n : ℚ)) * m⌋ : ℚ) = (s + d.n) * m) ↔
      ((↑⌊s * m⌋ : ℚ) = s * m) := by
    rw [hfloor, add_mul]
    push_cast
    exact add_right_cancel_iff
  have hEntry : h.entry m (⌊s * m⌋ + ((d.n * m : ℕ) : ℤ)) = h.entry m ⌊s * m⌋ := by
    simp only [Walls.entry, Int.add_emod_right]
  dsimp only
  by_cases hM : 0 < m ∧ ((↑⌊s * m⌋ : ℚ) = s * m)
  · rw [ite_eq_left hM, ite_eq_left ⟨hM.1, hActive.mpr hM.2⟩, hfloor, hEntry,
      mul_left_comm _ (h.entry m _), ← Complex.exp_add]
    congr 2
    have hn : (d.n : ℂ) ≠ 0 := by exact_mod_cast d.hn.ne'
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast hM.1.ne'
    push_cast
    field_simp
    ring
  · rw [ite_eq_right hM, ite_eq_right (fun hM' ↦ hM ⟨hM'.1, hActive.mp hM'.2⟩), mul_zero]

end FormalNeighborhoods
