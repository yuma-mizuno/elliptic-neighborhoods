module

import TauCeti.Data.Nat.Choose.Cast
public import FormalNeighborhoods.Formal.Normalize.Step

/-!
# The formal Poisson bracket and wall flows

The base derivative and the Euler operator define a Poisson bracket on series with entire coefficients. Hamiltonian wall flows preserve this bracket.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm Finset

/-- The Poisson bracket in the additive coordinate, normalized by 2πi. -/
abbrev poisson (F G : Series) : Series := ad poleDerivative 0 F G

theorem poisson_apply (F G : Series) :
    poisson F G = euler F * liftCoeff poleDerivative G - liftCoeff poleDerivative F * euler G := by
  simp [poisson, ad]

theorem poisson_antisymm (F G : Series) : poisson F G = -poisson G F := by
  simp only [poisson_apply]
  ring

private theorem euler_sub_series (F G : Series) : euler (F - G) = euler F - euler G := by
  ext j
  simp only [coeff_euler, map_sub, mul_sub]

private theorem poleD_euler_series {F : Series} (eF : Entire F) :
    liftCoeff poleDerivative (euler F) = euler (liftCoeff poleDerivative F) := by
  ext j z
  simp only [liftCoeff, coeff_mk, coeff_euler, Pi.mul_apply, Pi.natCast_apply, poleDerivative]
  change deriv (fun w ↦ (j : ℂ) * coeff j F w) z / kappa = _
  rw [deriv_const_mul _ (eF j z).differentiableAt, mul_div_assoc]

private theorem euler_poisson (F G : Series) : euler (poisson F G) =
    euler (euler F) * liftCoeff poleDerivative G + euler F * euler (liftCoeff poleDerivative G) -
      (euler (liftCoeff poleDerivative F) * euler G + liftCoeff poleDerivative F * euler (euler G)) := by
  simp only [poisson_apply, euler_sub_series, euler_mul]

private theorem poleD_poisson {F G : Series} (eF : Entire F) (eG : Entire G) :
    liftCoeff poleDerivative (poisson F G) =
      euler (liftCoeff poleDerivative F) * liftCoeff poleDerivative G +
        euler F * liftCoeff poleDerivative (liftCoeff poleDerivative G) -
        (liftCoeff poleDerivative (liftCoeff poleDerivative F) * euler G +
          liftCoeff poleDerivative F * euler (liftCoeff poleDerivative G)) := by
  rw [poisson_apply, liftCoeff_pole_sub (eF.euler.mul eG.lift_poleDerivative)
    (eF.lift_poleDerivative.mul eG.euler), poleD_mul eF.euler eG.lift_poleDerivative,
    poleD_mul eF.lift_poleDerivative eG.euler, poleD_euler_series eF, poleD_euler_series eG]

theorem poisson_jacobi {H F G : Series} (eH : Entire H) (eF : Entire F) (eG : Entire G) :
    poisson H (poisson F G) = poisson (poisson H F) G + poisson F (poisson H G) := by
  rw [poisson_apply H (poisson F G), poisson_apply (poisson H F) G, poisson_apply F (poisson H G), euler_poisson F G,
    euler_poisson H F, euler_poisson H G, poleD_poisson eF eG, poleD_poisson eH eF, poleD_poisson eH eG]
  ring

private theorem euler_rat_smul (q : ℚ) (F : Series) : euler (q • F) = q • euler F := by
  ext j
  simp only [coeff_euler, coeff_smul, mul_smul_comm]

private theorem poleD_rat_smul (q : ℚ) {F : Series} (eF : Entire F) :
    liftCoeff poleDerivative (q • F) = q • liftCoeff poleDerivative F := by
  ext j z
  rw [liftCoeff, coeff_mk, coeff_smul, coeff_smul, liftCoeff, coeff_mk]
  simp only [poleDerivative, Pi.smul_apply, Algebra.smul_def]
  change deriv (fun w ↦ (algebraMap ℚ ℂ q) * coeff j F w) z / kappa = _
  rw [deriv_const_mul _ (eF j z).differentiableAt, mul_div_assoc]

private theorem poisson_smul (q r : ℚ) {F G : Series} (eF : Entire F) (eG : Entire G) :
    poisson (q • F) (r • G) = (q * r) • poisson F G := by
  simp only [poisson_apply, euler_rat_smul, poleD_rat_smul q eF, poleD_rat_smul r eG,
    smul_mul_smul_comm, smul_sub]

private theorem poisson_sum_right {ι : Type} (s : Finset ι) (G : ι → Series)
    (eG : ∀ i, Entire (G i)) (H : Series) :
    poisson H (∑ i ∈ s, G i) = ∑ i ∈ s, poisson H (G i) := ad_sum s G eG H 0

private theorem poisson_sum_left {ι : Type} (s : Finset ι) (F : ι → Series)
    (eF : ∀ i, Entire (F i)) (H : Series) :
    poisson (∑ i ∈ s, F i) H = ∑ i ∈ s, poisson (F i) H := by
  rw [poisson_antisymm, poisson_sum_right s F eF H, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ (poisson_antisymm _ _).symm

private theorem iterate_poisson {H F G : Series} (eH : Entire H) (eF : Entire F) (eG : Entire G) (j : ℕ) :
    (poisson H)^[j] (poisson F G) = ∑ p ∈ antidiagonal j,
      j.choose p.1 • poisson ((poisson H)^[p.1] F) ((poisson H)^[p.2] G) := by
  have ent (i k : ℕ) : Entire (poisson ((poisson H)^[i] F) ((poisson H)^[k] G)) :=
    (eH.iterate_ad eF 0 i).adPole (eH.iterate_ad eG 0 k) 0
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := Series)
      (fun i k ↦ poisson ((poisson H)^[i] F) ((poisson H)^[k] G)) j,
      Function.iterate_succ_apply' (poisson H), ih,
      poisson_sum_right (antidiagonal j)
        (fun p : ℕ × ℕ ↦ j.choose p.1 • poisson ((poisson H)^[p.1] F) ((poisson H)^[p.2] G))
        (fun p ↦ (ent p.1 p.2).nat_smul _) H, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [show poisson H (j.choose p.1 • poisson ((poisson H)^[p.1] F) ((poisson H)^[p.2] G)) =
      j.choose p.1 • poisson H (poisson ((poisson H)^[p.1] F) ((poisson H)^[p.2] G)) from
      ad_nsmul H 0 _ (ent p.1 p.2),
      poisson_jacobi eH (eH.iterate_ad eF 0 p.1) (eH.iterate_ad eG 0 p.2),
      nsmul_add, add_comm, Function.iterate_succ_apply', Function.iterate_succ_apply',
      j.choose_symm_of_eq_add (mem_antidiagonal.mp hp).symm]

private theorem divided_poisson {H F G : Series} (eH : Entire H) (eF : Entire F) (eG : Entire G) (i : ℕ) :
    divided 0 H (poisson F G) i =
      ∑ p ∈ antidiagonal i, poisson (divided 0 H F p.1) (divided 0 H G p.2) := by
  have he := iterate_poisson eH eF eG i
  rw [divided, he, smul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [divided, divided, poisson_smul _ _ (eH.iterate_ad eF 0 p.1) (eH.iterate_ad eG 0 p.2),
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.inv_factorial_mul_choose _ _ _ (mem_antidiagonal.mp hp)]

private theorem Entire.divided_ad {H F : Series} (eH : Entire H) (eF : Entire F) (i : ℕ) :
    Entire (divided 0 H F i) := by
  intro j z
  rw [divided, coeff_smul, Algebra.smul_def]
  exact analyticAt_const.mul (eH.iterate_ad eF 0 i j z)

/-- Hamiltonian flow of positive transverse order preserves the Poisson bracket on series with
entire coefficients. -/
theorem poleFlow_poisson {H F G : Series} (eH : Entire H) (eF : Entire F) (eG : Entire G)
    (hH : coeff 0 H = 0) :
    poleFlow 0 H (poisson F G) = poisson (poleFlow 0 H F) (poleFlow 0 H G) := by
  apply PowerSeries.ext
  intro m
  have hm := Nat.lt_succ_self m
  have h := (poleFlow_jet 0 hH F m).ad (D := poleDerivative) (a := 0) (poleFlow_jet 0 hH G m)
  change AgreeBelow (m+1) (poisson (poleFlow 0 H F) (poleFlow 0 H G))
    (poisson (∑ i ∈ range (m+1), divided 0 H F i) (∑ i ∈ range (m+1), divided 0 H G i)) at h
  rw [poleFlow_jet 0 hH _ m m hm, h m hm, poisson_sum_left _ _ (eH.divided_ad eF),
    map_sum]
  simp_rw [poisson_sum_right _ _ (eH.divided_ad eG), map_sum, divided_poisson eH eF eG]
  simp_rw [map_sum]
  apply sum_antidiagonal_eq_sum_square
  intro p hp
  change coeff m (ad poleDerivative 0 (divided 0 H F p.1) (divided 0 H G p.2)) = 0
  have hOrder (U : Series) (i : ℕ) : AgreeBelow i (divided 0 H U i) 0 := by
    intro j hj
    rw [divided, coeff_smul, coeff_iterate_ad_eq_zero poleDerivative poleDerivative_zero 0 H U hH i j hj,
      smul_zero, map_zero]
  exact (ad_order 0 (hOrder F p.1) (hOrder G p.2) m hp).trans (map_zero _)

end FormalNeighborhoods
