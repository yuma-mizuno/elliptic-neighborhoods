module

public import FormalNeighborhoods.Formal.Flow.Defs

/-! The contribution of the highest wall coefficient to the transverse constant term. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries

namespace WallConstantTerm

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Apply a coefficient operator to each transverse coefficient of a formal power series. -/
def liftCoeff (D : R → R) (P : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun j ↦ D (coeff j P)

/-- The Hamiltonian operator on the numerator of a section of pole bound `a`, expressed in base
and Euler derivatives. -/
def ad (D : R → R) (a : ℕ) (H P : R⟦X⟧) : R⟦X⟧ :=
  euler H * liftCoeff D P - liftCoeff D H * (euler P - a • P)

/-- Equality of formal power series coefficients in all degrees strictly below the cutoff. -/
def AgreeBelow (m : ℕ) (P Q : R⟦X⟧) : Prop := ∀ j < m, coeff j P = coeff j Q

omit [Algebra ℚ R] in
theorem AgreeBelow.mul {m : ℕ} {H K P Q : R⟦X⟧}
    (hH : AgreeBelow m H K) (hP : AgreeBelow m P Q) : AgreeBelow m (H * P) (K * Q) := by
  intro j hj
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp := Finset.mem_antidiagonal.mp hp
  rw [hH _ (by omega), hP _ (by omega)]

omit [Algebra ℚ R] in
theorem AgreeBelow.ad {D : R → R} {a m : ℕ} {H K P Q : R⟦X⟧}
    (hH : AgreeBelow m H K) (hP : AgreeBelow m P Q) : AgreeBelow m (ad D a H P) (ad D a K Q) := by
  have hEuler {F G : R⟦X⟧} (h : AgreeBelow m F G) : AgreeBelow m (euler F) (euler G) :=
    fun j hj ↦ by simp only [coeff_euler, h j hj]
  have hLift {F G : R⟦X⟧} (h : AgreeBelow m F G) : AgreeBelow m (liftCoeff D F) (liftCoeff D G) :=
    fun j hj ↦ by simp only [liftCoeff, coeff_mk, h j hj]
  have hPole : AgreeBelow m (euler P - a • P) (euler Q - a • Q) :=
    fun j hj ↦ by simp only [map_sub, coeff_euler, map_nsmul, hP j hj]
  intro j hj
  rw [WallConstantTerm.ad, WallConstantTerm.ad, map_sub, map_sub,
    ((hEuler hH).mul (hLift hP)) j hj, ((hLift hH).mul hPole) j hj]

omit [Algebra ℚ R] in
private theorem coeff_ad_zero (D : R → R) (hD : D 0 = 0) (a : ℕ) (H P : R⟦X⟧)
    (h0 : coeff 0 H = 0) : coeff 0 (ad D a H P) = 0 := by
  simp [ad, euler, liftCoeff, h0, hD]

omit [Algebra ℚ R] in
theorem coeff_mul_difference {m : ℕ} (hm : 0 < m) {H K P Q : R⟦X⟧}
    (hH : AgreeBelow m H K) (hP : AgreeBelow m P Q) (hK : coeff 0 K = 0) :
    coeff m (H * P) - coeff m (K * Q) = (coeff m H - coeff m K) * coeff 0 P := by
  rw [coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (m, 0)]
  · rw [hP 0 hm, sub_mul]
  · intro p hp hne
    have hsum := Finset.mem_antidiagonal.mp hp
    have h₁ : p.1 < m := by
      by_contra! h
      exact hne (Prod.ext (by omega) (by omega))
    rw [hH _ h₁]
    by_cases h₂ : p.2 < m
    · rw [hP _ h₂, sub_self]
    · have hzero : p.1 = 0 := by omega
      simp [hzero, hK]
  · simp

omit [Algebra ℚ R] in
private theorem coeff_ad_difference (D : R → R) (hD : D 0 = 0) (a : ℕ) {m : ℕ}
    (hm : 0 < m) {H K P Q : R⟦X⟧} (hH : AgreeBelow m H K) (hP : AgreeBelow m P Q)
    (hK : coeff 0 K = 0) :
    coeff m (ad D a H P) - coeff m (ad D a K Q) =
      (m : R) * (coeff m H - coeff m K) * D (coeff 0 P) +
        (D (coeff m H) - D (coeff m K)) * (a • coeff 0 P) := by
  have hEuler : AgreeBelow m (euler H) (euler K) :=
    fun j hj ↦ by simp only [coeff_euler, hH j hj]
  have hLiftH : AgreeBelow m (liftCoeff D H) (liftCoeff D K) :=
    fun j hj ↦ by simp only [liftCoeff, coeff_mk, hH j hj]
  have hLiftP : AgreeBelow m (liftCoeff D P) (liftCoeff D Q) :=
    fun j hj ↦ by simp only [liftCoeff, coeff_mk, hP j hj]
  have hPole : AgreeBelow m (euler P - a • P) (euler Q - a • Q) :=
    fun j hj ↦ by simp only [map_sub, coeff_euler, map_nsmul, hP j hj]
  rw [ad, ad, map_sub, map_sub, sub_sub_sub_comm,
    coeff_mul_difference hm hEuler hLiftP (by simp [coeff_euler]),
    coeff_mul_difference hm hLiftH hPole (by simp [liftCoeff, hK, hD])]
  simp only [coeff_euler, liftCoeff, coeff_mk, map_sub, Nat.cast_zero, zero_mul, zero_sub,
    map_nsmul]
  ring

theorem coeff_flow (D : R → R) (a : ℕ) (H P : R⟦X⟧) (j : ℕ) :
    coeff j (flow D a H P) = ∑ i ∈ Finset.range (j + 1),
      (i.factorial : ℚ)⁻¹ • coeff j ((ad D a H)^[i] P) := by
  rw [flow, coeff_mk]
  rfl

theorem coeff_flow_zero (D : R → R) (a : ℕ) (H P : R⟦X⟧) :
    coeff 0 (flow D a H P) = coeff 0 P := by
  rw [coeff_flow]
  simp

theorem zero_flow (D : R → R) (hD : D 0 = 0) (a : ℕ) (P : R⟦X⟧) : flow D a 0 P = P := by
  have hLift : liftCoeff D 0 = 0 := by ext j; simp [liftCoeff, hD]
  have hAd (Q : R⟦X⟧) : ad D a 0 Q = 0 := by simp [ad, hLift, euler]
  ext j
  rw [coeff_flow, Finset.sum_range_succ']
  simp [Function.iterate_succ_apply', hAd]

omit [Algebra ℚ R] in
private theorem iterate_agree {D : R → R} {a m : ℕ} {H K P Q : R⟦X⟧}
    (hH : AgreeBelow m H K) (hP : AgreeBelow m P Q) (i : ℕ) :
    AgreeBelow m ((ad D a H)^[i] P) ((ad D a K)^[i] Q) := by
  induction i with
  | zero => exact hP
  | succ i ih => simpa only [Function.iterate_succ_apply'] using hH.ad ih

theorem AgreeBelow.flow {D : R → R} {a m : ℕ} {H K P Q : R⟦X⟧}
    (hH : AgreeBelow m H K) (hP : AgreeBelow m P Q) :
    AgreeBelow m (flow D a H P) (flow D a K Q) := by
  intro j hj
  rw [coeff_flow, coeff_flow]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [iterate_agree hH hP i j hj]

theorem coeff_flow_difference (D : R → R) (hD : D 0 = 0) (a : ℕ) {m : ℕ}
    (hm : 0 < m) {H K P Q : R⟦X⟧} (hH : AgreeBelow m H K) (hP : AgreeBelow m P Q)
    (hH₀ : coeff 0 H = 0) (hK₀ : coeff 0 K = 0) :
    coeff m (flow D a H P) - coeff m (flow D a K Q) =
      (coeff m P - coeff m Q) +
        ((m : R) * (coeff m H - coeff m K) * D (coeff 0 P) +
          (D (coeff m H) - D (coeff m K)) * (a • coeff 0 P)) := by
  have hHigher (i : ℕ) : coeff m ((ad D a H)^[i + 2] P) = coeff m ((ad D a K)^[i + 2] Q) := by
    rw [Function.iterate_succ_apply' (ad D a H) (i + 1) P,
      Function.iterate_succ_apply' (ad D a K) (i + 1) Q, ← sub_eq_zero]
    rw [coeff_ad_difference D hD a hm hH (iterate_agree hH hP (i + 1)) hK₀]
    simp [Function.iterate_succ_apply', coeff_ad_zero D hD a H _ hH₀, hD]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [coeff_flow, coeff_flow, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [hHigher, sub_self, Finset.sum_const_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, Function.iterate_zero_apply,
    Function.iterate_one]
  rw [coeff_ad_difference D hD a hm hH hP hK₀, add_comm]

omit [Algebra ℚ R] in
private theorem ad_x_mul (D : R → R) (hD : D 0 = 0) (a : ℕ) (H P : R⟦X⟧) :
    ad D (a + 1) H (X * P) = X * ad D a H P := by
  have hl : liftCoeff D (X * P) = X * liftCoeff D P := by
    ext j
    cases j <;> simp [liftCoeff, coeff_zero_X_mul, coeff_succ_X_mul, hD]
  have he : euler (X * P) = X * (euler P + P) := by
    ext j
    cases j with
    | zero => simp [coeff_euler, coeff_zero_X_mul]
    | succ j => simp [coeff_euler, coeff_succ_X_mul, add_mul]
  have ha : (a + 1) • (X * P) = X * (a • P + P) := by
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [ad, ad, hl, he, ha, ← mul_sub, add_sub_add_right_eq_sub]
  ring

omit [Algebra ℚ R] in
theorem coeff_iterate_ad_eq_zero (D : R → R) (hD : D 0 = 0) (a : ℕ) (H P : R⟦X⟧)
    (hH : coeff 0 H = 0) (i j : ℕ) (hj : j < i) : coeff j ((ad D a H)^[i] P) = 0 := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    cases j with
    | zero => exact coeff_ad_zero D hD a H _ hH
    | succ j =>
      have hAll : AgreeBelow (j + 1) ((ad D a H)^[i] P) 0 := by
        intro k hk
        rw [ih k (by omega), map_zero]
      have h0 : ad D a H 0 = 0 := by
        have hl : liftCoeff D 0 = 0 := by ext n; simp [liftCoeff, hD]
        simp [ad, hl, euler]
      simpa only [h0, map_zero, sub_zero, sub_self, zero_mul, mul_zero, add_zero] using
        coeff_ad_difference D hD a (Nat.zero_lt_succ j) (fun _ _ ↦ rfl) hAll hH

theorem flow_x_mul (D : R → R) (hD : D 0 = 0) (a : ℕ) (H P : R⟦X⟧)
    (hH : coeff 0 H = 0) : flow D (a + 1) H (X * P) = X * flow D a H P := by
  have he (i : ℕ) : (ad D (a + 1) H)^[i] (X * P) = X * (ad D a H)^[i] P := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply', ih, ad_x_mul D hD]
  ext j
  cases j with
  | zero => simp [coeff_flow_zero, coeff_zero_X_mul]
  | succ j =>
    rw [coeff_succ_X_mul, coeff_flow, coeff_flow, Finset.sum_range_succ]
    simp only [he, coeff_succ_X_mul,
      coeff_iterate_ad_eq_zero D hD a H P hH (j + 1) j (Nat.lt_succ_self _), smul_zero, add_zero]

theorem foldr_coeff_zero (D : R → R) (a : ℕ) (V : R⟦X⟧)
    (walls : List R⟦X⟧) : coeff 0 (walls.foldr (flow D a) V) = coeff 0 V := by
  induction walls with
  | nil => rfl
  | cons H walls ih => rw [List.foldr_cons, coeff_flow_zero, ih]

theorem foldr_flow_agree {ι : Type*} (D : R → R) (a m : ℕ) {V W : R⟦X⟧}
    (hVW : AgreeBelow m V W) (H K : ι → R⟦X⟧) (h : ∀ s, AgreeBelow m (H s) (K s))
    (ss : List ι) :
    AgreeBelow m (ss.foldr (fun s ↦ flow D a (H s)) V)
      (ss.foldr (fun s ↦ flow D a (K s)) W) := by
  induction ss with
  | nil => exact hVW
  | cons s ss ih => exact AgreeBelow.flow (h s) ih

private theorem coeff_foldr_difference (D : Derivation ℚ R R) (a m : ℕ) (hm : 0 < m)
    (V : R⟦X⟧) (walls : List R⟦X⟧) (hw : ∀ H ∈ walls, coeff 0 H = 0) :
    let P := walls.foldr (flow D a) V
    let Q := (walls.map (fun H ↦ (trunc m H : R⟦X⟧))).foldr (flow D a) V
    AgreeBelow m P Q ∧
      coeff m P - coeff m Q = (m : R) * coeff m walls.sum * D (coeff 0 V) +
        D (coeff m walls.sum) * (a • coeff 0 V) := by
  induction walls with
  | nil => simp [AgreeBelow]
  | cons H walls ih =>
    let K : R⟦X⟧ := trunc m H
    let P := walls.foldr (flow D a) V
    let Q := (walls.map (fun H ↦ (trunc m H : R⟦X⟧))).foldr (flow D a) V
    have hH : AgreeBelow m H K := fun j hj ↦ (coeff_coe_trunc_of_lt hj).symm
    have hH₀ : coeff 0 H = 0 := hw H (by simp)
    have hK₀ : coeff 0 K = 0 := (hH 0 hm).symm.trans hH₀
    have hK : coeff m K = 0 := by simp [K, Polynomial.coeff_coe, coeff_trunc]
    obtain ⟨hP, hPQ⟩ := ih (fun J hJ ↦ hw J (by simp [hJ]))
    change AgreeBelow m (flow D a H P) (flow D a K Q) ∧
      coeff m (flow D a H P) - coeff m (flow D a K Q) = _
    refine ⟨hH.flow hP, ?_⟩
    rw [coeff_flow_difference D (map_zero D) a hm hH hP hH₀ hK₀, hPQ, hK, foldr_coeff_zero]
    simp only [sub_zero, map_zero, List.sum_cons, map_add]
    ring

end WallConstantTerm

/-- Isolate the newest wall before any specialization or convergence argument.
ρ sends x to qx, v goes to t v, and ct extracts the constant coefficient in x. -/
theorem wall_constant_term {R : Type*} [CommRing R] [Algebra ℚ R]
    {A : Type*} [AddCommGroup A] (D : Derivation ℚ R R) (ct : R →+ A)
    (ρ : R ≃+* R) (t : Rˣ)
    (hd : ∀ x, ct (D x) = 0) (hρ : ∀ x, ct (ρ x) = ct x)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (U : PowerSeries R) (g : R)
    (hf : ρ (coeff 0 U) = (t : R)^a * coeff 0 U) (hg : ρ g = (t : R)^b * g)
    (walls : List (PowerSeries R)) (hw : ∀ H ∈ walls, coeff 0 H = 0) :
    let m := a + b
    let V := PowerSeries.mk fun j ↦ (t : R)^j * (↑(t⁻¹) : R)^a * ρ (coeff j U)
    let act (L : List (PowerSeries R)) := L.foldr (flow D a) V
    let low := walls.map fun H ↦ (trunc m H : PowerSeries R)
    let f := coeff 0 U
    ct (g * coeff m (act walls - U)) = ct (g * coeff m (act low - V)) +
      ct (coeff m walls.sum * (b • (g * D f) - a • (f * D g))) := by
  let m := a + b
  let V := PowerSeries.mk fun j ↦ (t : R)^j * (↑(t⁻¹) : R)^a * ρ (coeff j U)
  let P := walls.foldr (flow D a) V
  let Q := (walls.map (fun H ↦ (trunc m H : R⟦X⟧))).foldr (flow D a) V
  let f := coeff 0 U
  let w := coeff m walls.sum
  have ht : (↑(t⁻¹) : R)^a * (t : R)^a = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  have hV₀ : coeff 0 V = f := by
    simp only [V, f, coeff_mk, pow_zero, one_mul, hf, ← mul_assoc, ht]
  have hDeck : ct (g * coeff m V) = ct (g * coeff m U) := by
    simp only [V, coeff_mk]
    have hPow : (t : R)^m * (↑(t⁻¹) : R)^a = (t : R)^b := by
      rw [show m = b + a by dsimp [m]; exact Nat.add_comm _ _, pow_add, mul_assoc,
        mul_comm ((t : R)^a), ht, mul_one]
    rw [hPow, ← mul_assoc, mul_comm g, ← hg, ← map_mul, hρ]
  have hDiff := (WallConstantTerm.coeff_foldr_difference D a m (by dsimp [m]; omega) V walls hw).2
  change coeff m P - coeff m Q = (m : R) * w * D (coeff 0 V) + D w * (a • coeff 0 V) at hDiff
  rw [hV₀] at hDiff
  have hCorrection :
      ct (g * (coeff m P - coeff m Q)) = ct (w * (b • (g * D f) - a • (f * D g))) := by
    rw [hDiff, show g * ((m : R) * w * D f + D w * (a • f)) =
      w * (b • (g * D f) - a • (f * D g)) + a • D (g * w * f) by
        rw [D.leibniz, D.leibniz]
        simp only [m, Nat.cast_add, nsmul_eq_mul, smul_eq_mul]
        ring, map_add, map_nsmul, hd, nsmul_zero, add_zero]
  change ct (g * coeff m (P - U)) = ct (g * coeff m (Q - V)) +
    ct (w * (b • (g * D f) - a • (f * D g)))
  simp only [map_sub, mul_sub] at hCorrection ⊢
  rw [hDeck, ← hCorrection]
  abel

end FormalNeighborhoods
