module

import TauCeti.Data.Nat.Choose.Cast
public import FormalNeighborhoods.Harmonic.Formal.Poisson
import TauCeti.RingTheory.Derivation.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.BilinearMap

/-! Exponentiation of positive-order Hamiltonian derivations. -/
public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Finset

/-- In degree `m` only the iterates through `m` can contribute when the Hamiltonian
has positive order. -/
@[expose] def hamiltonFlow (H F : Series) : Series :=
  PowerSeries.mk fun m z ↦ ∑ k ∈ range (m + 1),
    coeff m ((bracket H)^[k] F) z / k.factorial

theorem rayFlow_eq_flow {d : Data} (h : Walls d) (s : ℚ) (F : Series) :
    rayFlow h s F = hamiltonFlow (wall h s) F := by
  unfold rayFlow hamiltonFlow
  rfl

theorem bracket_iterate_order_mul {H F : Series} {m a : ℕ} (hH : JetEq m H 0)
    (hF : JetEq a F 0) (k : ℕ) : JetEq (k * m + a) ((bracket H)^[k] F) 0 := by
  induction k with
  | zero => simpa only [zero_mul, zero_add, Function.iterate_zero_apply] using hF
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, show k * m + m + a = m + (k * m + a) by omega]
    exact bracket_order hH ih

theorem bracket_iterate_order {H F : Series} (hH : JetEq 1 H 0)
    {a : ℕ} (hF : JetEq a F 0) (k : ℕ) : JetEq (k + a) ((bracket H)^[k] F) 0 := by
  induction k with
  | zero => simpa only [zero_add, Function.iterate_zero_apply] using hF
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.succ_add, ← Nat.one_add]
    exact bracket_order hH ih

theorem JetEq.hamiltonFlow {H F G : Series} {k : ℕ} (h : JetEq k F G) :
    JetEq k (FormalNeighborhoods.hamiltonFlow H F) (FormalNeighborhoods.hamiltonFlow H G) := by
  have hiter (i : ℕ) : JetEq k ((FormalNeighborhoods.bracket H)^[i] F)
      ((FormalNeighborhoods.bracket H)^[i] G) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (JetEq.refl H).bracket ih
  intro j hj
  funext z
  simp only [FormalNeighborhoods.hamiltonFlow, coeff_mk]
  exact sum_congr rfl fun i _ ↦ by rw [hiter i j hj]

theorem flow_preserves_order {H F : Series} {m k : ℕ} (hH : JetEq m H 0)
    (hF : JetEq k F 0) : JetEq k (hamiltonFlow H F) 0 := by
  intro j hj
  funext z
  simp only [hamiltonFlow, coeff_mk, map_zero]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [bracket_iterate_order_mul hH hF i j (by omega), map_zero]
  exact zero_div _

/-- In the first degree that a positive-order Hamiltonian can change, its exponential
has just the identity and the first Hamiltonian derivative. -/
theorem flow_leading {H F : Series} {m k : ℕ} (hm : 0 < m)
    (hH : JetEq m H 0) (hF : JetEq k F 0) :
    JetEq (m + k + 1) (hamiltonFlow H F) (F + bracket H F) := by
  intro j hj
  funext z
  simp only [hamiltonFlow, coeff_mk, map_add, Pi.add_apply]
  cases j with
  | zero =>
    have h := bracket_order hH hF 0 (by omega)
    simp only [map_zero] at h
    simp [h]
  | succ j =>
    have hle : range 2 ⊆ range (j + 1 + 1) := range_mono (by omega)
    rw [← sum_subset hle]
    · simp [sum_range_succ]
    · intro i _ hi
      have hi' : 2 ≤ i := by rw [mem_range] at hi; omega
      have hbound : j + 1 < i * m + k := by
        have hprod := Nat.mul_le_mul_right m hi'
        omega
      rw [bracket_iterate_order_mul hH hF i (j + 1) hbound, map_zero]
      exact zero_div _

theorem flow_identity_below {H F : Series} {m k : ℕ} (hm : 0 < m)
    (hH : JetEq m H 0) (hF : JetEq k F 0) :
    JetEq (m + k) (hamiltonFlow H F) F := by
  have h := (JetEq.refl F).add (bracket_order hH hF)
  exact ((flow_leading hm hH hF).mono (by omega)).trans (by simpa only [add_zero] using h)

theorem hamiltonian_iterate_coe {H : entireSeries} (F : entireSeries) (k : ℕ) :
    ((hamiltonianDerivation H)^[k] F).val = (bracket H.val)^[k] F.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hamiltonianDerivation_apply, ih]

/-- The `i`th iterate of a Hamiltonian derivation divided by `i!`, as used in the filtered
exponential. -/
@[expose] def hamiltonDivided (H F : entireSeries) (k : ℕ) : Series :=
  (k.factorial : ℂ)⁻¹ • ((hamiltonianDerivation H)^[k] F).val

private def dividedEntire (H F : entireSeries) (k : ℕ) : entireSeries :=
  (k.factorial : ℂ)⁻¹ • (hamiltonianDerivation H)^[k] F

private theorem dividedEntire_coe (H F : entireSeries) (k : ℕ) :
    (dividedEntire H F k).val = hamiltonDivided H F k := by
  rw [dividedEntire, Subalgebra.coe_smul, hamiltonDivided]

theorem coeff_divided (H F : entireSeries) (k m : ℕ) (z : ℂ) :
    coeff m (hamiltonDivided H F k) z = coeff m ((bracket H.val)^[k] F.val) z / k.factorial := by
  rw [hamiltonDivided, hamiltonian_iterate_coe, Algebra.smul_def, PowerSeries.algebraMap_apply, coeff_C_mul]
  change (k.factorial : ℂ)⁻¹ * coeff m ((bracket H.val)^[k] F.val) z = _
  rw [div_eq_mul_inv, mul_comm]

private theorem order_divided {H : entireSeries} (hH : JetEq 1 H.val 0) (F : entireSeries)
    (k : ℕ) : JetEq k (hamiltonDivided H F k) 0 := by
  intro j hj
  funext z
  rw [coeff_divided, bracket_iterate_order hH (eqBelow_zero _ _) k j (by omega), map_zero]
  exact zero_div _

theorem flow_eqBelow_sum {H : entireSeries} (hH : JetEq 1 H.val 0) (F : entireSeries)
    (M : ℕ) : JetEq (M + 1) (hamiltonFlow H.val F.val) (∑ k ∈ range (M + 1), hamiltonDivided H F k) := by
  intro j hj
  have hj' : j + 1 ≤ M + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp hj)
  funext z
  simp only [hamiltonFlow, coeff_mk, map_sum, Finset.sum_apply]
  simp_rw [← coeff_divided H F]
  exact sum_subset (range_mono hj') fun k _ hk ↦ by
    rw [order_divided hH F k j (Nat.lt_of_not_ge fun h ↦ hk (mem_range.mpr (Nat.lt_succ_iff.mpr h))),
      map_zero]
    rfl

private theorem hamilton_divided_mul (H F G : entireSeries) (m : ℕ) :
    hamiltonDivided H (F * G) m = ∑ p ∈ antidiagonal m, hamiltonDivided H F p.1 * hamiltonDivided H G p.2 := by
  let D := hamiltonianDerivation H
  have h : (D^[m] (F * G)).val =
      ∑ p ∈ antidiagonal m, m.choose p.1 • ((D^[p.1] F).val * (D^[p.2] G).val) := by
    change (entireSeries.val (D^[m] (F * G))) = _
    rw [D.iterate_apply_mul, map_sum]
    simp only [map_nsmul, map_mul]
    rfl
  unfold hamiltonDivided
  change (m.factorial : ℂ)⁻¹ • (D^[m] (F * G)).val =
    ∑ p ∈ antidiagonal m, (p.1.factorial : ℂ)⁻¹ • (D^[p.1] F).val *
      ((p.2.factorial : ℂ)⁻¹ • (D^[p.2] G).val)
  rw [h, smul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_mul_smul_comm]
  rw [Nat.inv_factorial_mul_choose _ _ _ (mem_antidiagonal.mp hp)]

/-- Exponentiation of a positive-order Hamiltonian derivation preserves multiplication. -/
theorem flow_mul {H F G : Series} (hH : Entire H) (hF : Entire F) (hG : Entire G)
    (hH₀ : JetEq 1 H 0) :
    hamiltonFlow H (F * G) = hamiltonFlow H F * hamiltonFlow H G := by
  let h : entireSeries := ⟨H, hH⟩
  let f : entireSeries := ⟨F, hF⟩
  let g : entireSeries := ⟨G, hG⟩
  apply PowerSeries.ext
  intro m
  change coeff m (hamiltonFlow h.val (f * g).val) = coeff m (hamiltonFlow h.val f.val * hamiltonFlow h.val g.val)
  have hm := Nat.lt_succ_self m
  rw [flow_eqBelow_sum (H := h) hH₀ (f * g) m m hm,
    ((flow_eqBelow_sum (H := h) hH₀ f m).mul (flow_eqBelow_sum (H := h) hH₀ g m)) m hm]
  simp only [hamilton_divided_mul, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_antidiagonal_eq_sum_square
  intro p hp
  exact (jetOrder_mul (order_divided hH₀ f p.1) (order_divided hH₀ g p.2) m hp).trans (map_zero _)

theorem entire_flow {H F : Series} (hH : Entire H) (hF : Entire F) (hH₀ : JetEq 1 H 0) :
    Entire (hamiltonFlow H F) := by
  intro m z
  let F' : entireSeries := ⟨F, hF⟩
  let H' : entireSeries := ⟨H, hH⟩
  rw [flow_eqBelow_sum hH₀ F' m m (Nat.lt_succ_self m) (H := H'), map_sum]
  exact Finset.analyticAt_sum _ fun k _ ↦ by
    rw [← dividedEntire_coe]
    exact (dividedEntire H' F' k).property m z

private theorem poisson_iterate (H F G : entireSeries) (m : ℕ) :
    ((hamiltonianDerivation H)^[m]) (poissonBracket F G) =
      ∑ p ∈ antidiagonal m, m.choose p.1 •
        poissonBracket ((hamiltonianDerivation H)^[p.1] F) ((hamiltonianDerivation H)^[p.2] G) := by
  let D := hamiltonianDerivation H
  change D^[m] (poissonBracket F G) =
    ∑ p ∈ antidiagonal m, m.choose p.1 • poissonBracket (D^[p.1] F) (D^[p.2] G)
  have hD (A B : entireSeries) :
      D (poissonBracket A B) = poissonBracket (D A) B + poissonBracket A (D B) :=
    by simpa only [poissonBracket_eq_hamiltonian] using hamiltonian_jacobi H A B
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j ↦ poissonBracket (D^[i] F) (D^[j] G))]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, hD, nsmul_add, sum_add_distrib]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun p hp ↦ by
      rw [m.choose_symm_of_eq_add (mem_antidiagonal.mp hp).symm]

private theorem divided_poisson (H F G : entireSeries) (m : ℕ) :
    hamiltonDivided H (poissonBracket F G) m =
      ∑ p ∈ antidiagonal m, bracket (hamiltonDivided H F p.1) (hamiltonDivided H G p.2) := by
  have h : dividedEntire H (poissonBracket F G) m =
      ∑ p ∈ antidiagonal m, poissonBracket (dividedEntire H F p.1) (dividedEntire H G p.2) := by
    simp only [dividedEntire, poisson_iterate, smul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    simp only [map_smul, LinearMap.smul_apply]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
    rw [Nat.inv_factorial_mul_choose _ _ _ (mem_antidiagonal.mp hp), mul_comm]
  have hc := congrArg entireSeries.val h
  rw [map_sum] at hc
  simpa only [Subalgebra.val_apply, dividedEntire_coe, poissonBracket_apply] using hc

/-- The Hamiltonian exponential preserves the Poisson bracket. -/
theorem flow_poisson {H F G : Series} (hH : Entire H) (hF : Entire F) (hG : Entire G)
    (hH₀ : JetEq 1 H 0) :
    hamiltonFlow H (bracket F G) = bracket (hamiltonFlow H F) (hamiltonFlow H G) := by
  let h : entireSeries := ⟨H, hH⟩
  let f : entireSeries := ⟨F, hF⟩
  let g : entireSeries := ⟨G, hG⟩
  apply PowerSeries.ext
  intro m
  have hm := Nat.lt_succ_self m
  change coeff m (hamiltonFlow h.val (bracket f.val g.val)) =
    coeff m (bracket (hamiltonFlow h.val f.val) (hamiltonFlow h.val g.val))
  rw [← poissonBracket_apply f g, flow_eqBelow_sum hH₀ (poissonBracket f g) m m hm,
    ((flow_eqBelow_sum hH₀ f m).bracket (flow_eqBelow_sum hH₀ g m)) m hm]
  simp only [divided_poisson, map_sum]
  have hsum (A : entireSeries) : (∑ k ∈ range (m + 1), dividedEntire h A k : entireSeries).val =
      ∑ k ∈ range (m + 1), hamiltonDivided h A k := by
    change entireSeries.val (∑ k ∈ range (m + 1), dividedEntire h A k) = _
    simp only [map_sum, Subalgebra.val_apply, dividedEntire_coe]
  conv_rhs =>
    rw [← hsum f, ← hsum g, ← poissonBracket_apply, LinearMap.map_sum₂]
  simp_rw [map_sum, ← Subalgebra.val_apply, map_sum, Subalgebra.val_apply, poissonBracket_apply,
    dividedEntire_coe]
  refine sum_antidiagonal_eq_sum_square m
    (fun p ↦ coeff m (bracket (hamiltonDivided h f p.1) (hamiltonDivided h g p.2))) fun p hp ↦ ?_
  exact (bracket_order (order_divided hH₀ f p.1) (order_divided hH₀ g p.2) m hp).trans (map_zero _)

private def hamEnd (H : entireSeries) : Module.End ℂ entireSeries :=
  (hamiltonianDerivation H).toLinearMap

private theorem hamEnd_add (H K : entireSeries) : hamEnd (H + K) = hamEnd H + hamEnd K := by
  have h (A B : entireSeries) : hamEnd A B = poissonBracket A B := by
    rw [poissonBracket_eq_hamiltonian]
    rfl
  apply LinearMap.ext
  intro F
  rw [LinearMap.add_apply, h, h, h, map_add, LinearMap.add_apply]

private def dividedEnd (H : entireSeries) (k : ℕ) : Module.End ℂ entireSeries :=
  (k.factorial : ℂ)⁻¹ • hamEnd H ^ k

private theorem dividedEnd_apply (H F : entireSeries) (k : ℕ) :
    dividedEnd H k F = dividedEntire H F k := by
  rw [dividedEnd, LinearMap.smul_apply, pow_apply_eq_iterate]
  rfl

theorem flow_add {H F G : Series} (hH : Entire H) (hF : Entire F) (hG : Entire G)
    (hH₀ : JetEq 1 H 0) : hamiltonFlow H (F + G) = hamiltonFlow H F + hamiltonFlow H G := by
  let h : entireSeries := ⟨H, hH⟩
  let f : entireSeries := ⟨F, hF⟩
  let g : entireSeries := ⟨G, hG⟩
  apply PowerSeries.ext
  intro m
  change coeff m (hamiltonFlow h.val (f + g).val) = coeff m (hamiltonFlow h.val f.val + hamiltonFlow h.val g.val)
  have hm := Nat.lt_succ_self m
  rw [flow_eqBelow_sum hH₀ (f + g) m m hm,
    ((flow_eqBelow_sum hH₀ f m).add (flow_eqBelow_sum hH₀ g m)) m hm]
  simp only [map_add, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← dividedEntire_coe, ← dividedEnd_apply, map_add, Subalgebra.coe_add, map_add,
    dividedEnd_apply, dividedEnd_apply, dividedEntire_coe, dividedEntire_coe]

private theorem dividedEnd_add {H K : entireSeries} (hr : Commute (hamEnd H) (hamEnd K)) (m : ℕ) :
    dividedEnd (H + K) m =
      ∑ p ∈ antidiagonal m, dividedEnd H p.1 * dividedEnd K p.2 := by
  simp only [dividedEnd, hamEnd_add, hr.add_pow', smul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.inv_factorial_mul_choose _ _ _ (mem_antidiagonal.mp hp),
    smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem divided_congr {H F G : entireSeries} {m : ℕ}
    (h : JetEq m F.val G.val) (k : ℕ) : JetEq m (hamiltonDivided H F k) (hamiltonDivided H G k) := by
  have h' (i : ℕ) : JetEq m ((bracket H.val)^[i] F.val) ((bracket H.val)^[i] G.val) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (JetEq.refl H.val).bracket ih
  intro j hj
  funext z
  rw [coeff_divided, coeff_divided, h' k j hj]

private theorem divided_comp_order {H K : entireSeries} (hH : JetEq 1 H.val 0)
    (hK : JetEq 1 K.val 0) (F : entireSeries) (i j : ℕ) :
    JetEq (i + j) (hamiltonDivided H (dividedEntire K F j) i) 0 := by
  intro k hk
  funext z
  have h : JetEq j (dividedEntire K F j).val 0 := by
    rw [dividedEntire_coe]
    exact order_divided hK F j
  rw [coeff_divided, bracket_iterate_order hH h i k hk, map_zero]
  exact zero_div _

private theorem commute_hamEnd {H K : entireSeries} (h : bracket H.val K.val = 0) :
    Commute (hamEnd H) (hamEnd K) := by
  have h' : hamiltonianDerivation H K = 0 := Subtype.ext (hamiltonianDerivation_apply H K ▸ h)
  show hamEnd H * hamEnd K = hamEnd K * hamEnd H
  apply LinearMap.ext
  intro F
  change hamiltonianDerivation H (hamiltonianDerivation K F) =
    hamiltonianDerivation K (hamiltonianDerivation H F)
  rw [hamiltonian_jacobi, h']
  have h0 : hamiltonianDerivation 0 F = 0 := by
    rw [← poissonBracket_eq_hamiltonian, map_zero, LinearMap.zero_apply]
  rw [h0, zero_add]

/-- Commuting positive-order Hamiltonians exponentiate to the composite of their flows,
with the left summand acting last. -/
theorem flow_add_of_commute {H K F : Series} (hH : Entire H) (hK : Entire K) (hF : Entire F)
    (hH₀ : JetEq 1 H 0) (hK₀ : JetEq 1 K 0) (hcommute : bracket H K = 0) :
    hamiltonFlow (H + K) F = hamiltonFlow H (hamiltonFlow K F) := by
  let h : entireSeries := ⟨H, hH⟩
  let k : entireSeries := ⟨K, hK⟩
  let f : entireSeries := ⟨F, hF⟩
  let fk : entireSeries := ⟨hamiltonFlow K F, entire_flow hK hF hK₀⟩
  apply PowerSeries.ext
  intro m
  change coeff m (hamiltonFlow (h + k).val f.val) = coeff m (hamiltonFlow h.val fk.val)
  have hpos : JetEq 1 (h + k).val 0 := by
    rw [Subalgebra.coe_add]
    simpa only [zero_add] using hH₀.add hK₀
  rw [flow_eqBelow_sum (H := h + k) hpos f m m (Nat.lt_succ_self m),
    flow_eqBelow_sum (H := h) hH₀ fk m m (Nat.lt_succ_self m), map_sum, map_sum]
  let t : entireSeries := ∑ j ∈ range (m + 1), dividedEntire k f j
  have ht : JetEq (m + 1) fk.val t.val := by
    change JetEq (m + 1) (hamiltonFlow k.val f.val) (entireSeries.val (∑ j ∈ range (m + 1),
      dividedEntire k f j))
    rw [map_sum]
    simp only [Subalgebra.val_apply, dividedEntire_coe]
    exact flow_eqBelow_sum (H := k) hK₀ f m
  calc
    _ = ∑ n ∈ range (m + 1), ∑ p ∈ antidiagonal n,
        coeff m (hamiltonDivided h (dividedEntire k f p.2) p.1) := by
      refine sum_congr rfl fun n _ ↦ ?_
      have hn := congrArg (fun D : Module.End ℂ entireSeries ↦ D f)
        (dividedEnd_add (commute_hamEnd (H := h) (K := k) hcommute) n)
      simp only [LinearMap.sum_apply, mul_apply_eq_comp, dividedEnd_apply] at hn
      change coeff m (entireSeries.val (dividedEntire (h + k) f n)) = _
      rw [hn, map_sum, map_sum]
      simp only [Subalgebra.val_apply, dividedEntire_coe]
    _ = ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
        coeff m (hamiltonDivided h (dividedEntire k f j) i) :=
      sum_antidiagonal_eq_sum_square m
        (fun p ↦ coeff m (hamiltonDivided h (dividedEntire k f p.2) p.1)) fun p hp ↦
          (divided_comp_order (H := h) (K := k) hH₀ hK₀ f p.1 p.2 m hp).trans (map_zero _)
    _ = ∑ i ∈ range (m + 1), coeff m (hamiltonDivided h fk i) := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [divided_congr (H := h) ht i m (Nat.lt_succ_self m)]
      have hi := map_sum (dividedEnd h i) (fun j ↦ dividedEntire k f j) (range (m + 1))
      simp only [dividedEnd_apply] at hi
      change _ = coeff m (entireSeries.val (dividedEntire h t i))
      rw [show dividedEntire h t i = _ from hi, map_sum, map_sum]
      simp only [Subalgebra.val_apply, dividedEntire_coe]

theorem rayFlow_mul {d : Data} (h : Walls d) (s : ℚ) {F G : Series}
    (hF : Entire F) (hG : Entire G) :
    rayFlow h s (F * G) = rayFlow h s F * rayFlow h s G := by
  simp only [rayFlow_eq_flow]
  exact flow_mul (entire_wall h s) hF hG (wall_positive h s)

theorem rayFlow_poisson {d : Data} (h : Walls d) (s : ℚ) {F G : Series}
    (hF : Entire F) (hG : Entire G) :
    rayFlow h s (bracket F G) = bracket (rayFlow h s F) (rayFlow h s G) := by
  simp only [rayFlow_eq_flow]
  exact flow_poisson (entire_wall h s) hF hG (wall_positive h s)

theorem rayFlow_add {d : Data} (h k : Walls d) (s : ℚ) {F : Series} (hF : Entire F) :
    rayFlow (h + k) s F = rayFlow h s (rayFlow k s F) := by
  simp only [rayFlow_eq_flow, wall_add]
  exact flow_add_of_commute (entire_wall h s) (entire_wall k s) hF
    (wall_positive h s) (wall_positive k s) (bracket_walls_same_slope h k s)

end FormalNeighborhoods
