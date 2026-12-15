module

public import EllipticNeighborhoods.Projection.WallResidue
public import EllipticNeighborhoods.Formal.Raising
public import EllipticNeighborhoods.Walls.CutCharts

/-! Wall action on Laurent series with a fixed pole bound. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Series Finset

variable {H F G : Series} {m : ℕ}

theorem poleBracket_order (m : ℕ) {a b : ℕ} (hH : EqBelow a H 0)
    (hF : EqBelow b F 0) : EqBelow (a+b) (poleBracket m H F) 0 := by
  have he : EqBelow a (C (fun _ ↦ kappa⁻¹ * (m : ℂ)) * dz H) 0 := by
    intro k hk
    rw [coeff_C_mul, coeff_dz, hH k hk]
    simp
  simpa only [add_zero, poleBracket] using (bracket_order hH hF).add (order_mul he hF)

theorem poleBracket_iterate_order (m : ℕ) {a : ℕ} (hH : EqBelow 1 H 0)
    (hF : EqBelow a F 0) (j : ℕ) : EqBelow (j+a) ((poleBracket m H)^[j] F) 0 := by
  induction j with
  | zero => simpa only [zero_add, Function.iterate_zero_apply] using hF
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.succ_add, ← Nat.one_add]
    exact poleBracket_order m hH ih

theorem poleBracket_leibniz (m : ℕ) (hF : Entire F) (hG : Entire G) :
    poleBracket m H (F*G) = bracket H F * G + F * poleBracket m H G := by
  unfold poleBracket
  rw [bracket_leibniz hF hG]
  ring

private def poleEnd (m : ℕ) (H : entireSeries) : entireSeries →ₗ[ℂ] entireSeries where
  toFun F := ⟨poleBracket m H.val F.val, entire_poleBracket H.property F.property⟩
  map_add' F G := by
    apply Subtype.ext
    have hh := map_add (hamiltonianDerivation H) F G
    have h := congrArg Subtype.val hh
    simp only [hamiltonianDerivation_apply, Subalgebra.coe_add] at h
    change poleBracket m H.val (F.val+G.val) = poleBracket m H.val F.val + poleBracket m H.val G.val
    unfold poleBracket
    rw [h]
    ring
  map_smul' r F := by
    apply Subtype.ext
    have hh := (hamiltonianDerivation H).toLinearMap.map_smul r F
    have h := congrArg Subtype.val hh
    simp only [Derivation.coeFn_coe, hamiltonianDerivation_apply, Subalgebra.coe_smul] at h
    change poleBracket m H.val (r • F.val) = r • poleBracket m H.val F.val
    unfold poleBracket
    rw [h, smul_add, mul_smul_comm]

private theorem poleEnd_coe (m : ℕ) (H F : entireSeries) (j : ℕ) :
    ((poleEnd m H)^[j] F).val = (poleBracket m H.val)^[j] F.val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

private theorem poleEnd_mul (m : ℕ) (H : entireSeries) (j : ℕ) (F G : entireSeries) :
    (poleEnd m H)^[j] (F * G) =
      ∑ p ∈ antidiagonal j, j.choose p.1 •
        ((hamiltonianDerivation H)^[p.1] F * (poleEnd m H)^[p.2] G) := by
  let D := hamiltonianDerivation H
  let E := poleEnd m H
  have hleibniz (F G : entireSeries) : E (F * G) = D F * G + F * E G :=
    Subtype.ext (by
      simp only [E, D, Subalgebra.coe_add, Subalgebra.coe_mul, hamiltonianDerivation_apply]
      exact poleBracket_leibniz m F.property G.property)
  change E^[j] (F * G) =
    ∑ p ∈ antidiagonal j, j.choose p.1 • (D^[p.1] F * E^[p.2] G)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (M := entireSeries) (fun i j => D^[i] F * E^[j] G) j]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, hleibniz,
      nsmul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun p hp ↦ ?_
    rw [j.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hp).symm]

private def dividedPole (m : ℕ) (H F : entireSeries) (j : ℕ) : Series :=
  (j.factorial : ℂ)⁻¹ • ((poleEnd m H)^[j] F).val

private def dividedReg (H F : entireSeries) (j : ℕ) : Series :=
  (j.factorial : ℂ)⁻¹ • ((hamiltonianDerivation H)^[j] F).val

private theorem coeff_dividedPole (m : ℕ) (H F : entireSeries) (j k : ℕ) (z : ℂ) :
    coeff k (dividedPole m H F j) z = coeff k ((poleBracket m H.val)^[j] F.val) z / j.factorial := by
  rw [dividedPole, poleEnd_coe, Algebra.smul_def, PowerSeries.algebraMap_apply, coeff_C_mul]
  change (j.factorial : ℂ)⁻¹ * coeff k ((poleBracket m H.val)^[j] F.val) z = _
  rw [div_eq_mul_inv, mul_comm]

private theorem poleBracket_zero (H F : Series) : poleBracket 0 H F = bracket H F := by
  simp [poleBracket, show C (fun _ : ℂ ↦ (0 : ℂ)) = (0 : Series) from map_zero C]

private theorem poleFlow_zero (H F : Series) : poleFlow 0 H F = flow H F := by
  simp only [poleFlow, flow, show poleBracket 0 H = bracket H from funext (poleBracket_zero H)]

private theorem dividedPole_zero (H F : entireSeries) (j : ℕ) :
    dividedPole 0 H F j = dividedReg H F j := by
  unfold dividedPole dividedReg
  congr 1
  rw [poleEnd_coe, show poleBracket 0 H.val = bracket H.val from funext (poleBracket_zero H.val)]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hamiltonianDerivation_apply, ih]

private theorem order_dividedPole (m : ℕ) {H : entireSeries} (hH : EqBelow 1 H.val 0)
    (F : entireSeries) (j : ℕ) : EqBelow j (dividedPole m H F j) 0 := by
  intro k hk
  funext z
  rw [coeff_dividedPole, poleBracket_iterate_order m hH (eqBelow_zero _ _) j k (by omega), map_zero]
  exact zero_div _

private theorem poleFlow_eqBelow_sum (m : ℕ) {H : entireSeries} (hH : EqBelow 1 H.val 0)
    (F : entireSeries) (M : ℕ) :
    EqBelow (M+1) (poleFlow m H.val F.val) (∑ j ∈ range (M+1), dividedPole m H F j) := by
  intro k hk
  funext z
  simp only [poleFlow, coeff_mk, map_sum, Finset.sum_apply]
  simp_rw [← coeff_dividedPole m H F]
  exact sum_subset (range_mono (by omega)) fun j _ hj ↦ by
    rw [order_dividedPole m hH F j k (by simp only [mem_range] at hj; omega), map_zero]
    rfl

private theorem dividedPole_mul (m : ℕ) (H F G : entireSeries) (j : ℕ) :
    dividedPole m H (F*G) j =
      ∑ p ∈ antidiagonal j, dividedReg H F p.1 * dividedPole m H G p.2 := by
  unfold dividedPole dividedReg
  rw [poleEnd_mul]
  change (j.factorial : ℂ)⁻¹ • entireSeries.val (∑ p ∈ antidiagonal j, j.choose p.1 •
    ((hamiltonianDerivation H)^[p.1] F * (poleEnd m H)^[p.2] G)) = _
  rw [map_sum, smul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [map_nsmul, map_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_mul_smul_comm,
    inv_factorial_choose (mem_antidiagonal.mp hp)]
  rfl

theorem poleFlow_mul (m : ℕ) (hH : Entire H) (hF : Entire F) (hG : Entire G)
    (hH₀ : EqBelow 1 H 0) :
    poleFlow m H (F*G) = flow H F * poleFlow m H G := by
  let h : entireSeries := ⟨H, hH⟩
  let f : entireSeries := ⟨F, hF⟩
  let g : entireSeries := ⟨G, hG⟩
  apply PowerSeries.ext
  intro k
  change coeff k (poleFlow m h.val (f*g).val) =
    coeff k (flow h.val f.val * poleFlow m h.val g.val)
  have hk := Nat.lt_succ_self k
  rw [← poleFlow_zero, poleFlow_eqBelow_sum m hH₀ (f*g) k k hk,
    ((poleFlow_eqBelow_sum 0 hH₀ f k).mul (poleFlow_eqBelow_sum m hH₀ g k)) k hk]
  simp only [dividedPole_zero, dividedPole_mul, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_antidiagonal_eq_sum_square
  intro p hp
  rw [← dividedPole_zero]
  exact (order_mul (order_dividedPole 0 hH₀ f p.1)
    (order_dividedPole m hH₀ g p.2) k hp).trans (map_zero _)

theorem entire_poleFlow (m : ℕ) (hH : Entire H) (hF : Entire F) : Entire (poleFlow m H F) := by
  intro k z
  rw [poleFlow, coeff_mk]
  convert (Finset.analyticAt_sum (range (k+1)) (f := fun j r ↦
    coeff k ((poleBracket m H)^[j] F) r / (j.factorial : ℂ))
    (fun j _ ↦ (entire_iterate_poleBracket m j hH hF k z).div_const)) using 1
  funext r
  exact (Finset.sum_apply r (range (k+1)) (fun j (t : ℂ) ↦
    coeff k ((poleBracket m H)^[j] F) t / (j.factorial : ℂ))).symm

private theorem bracket_X_pow (H : Series) (m : ℕ) :
    bracket H (X ^ m) = - (C (fun _ ↦ kappa⁻¹ * (m : ℂ)) * dz H * X ^ m) := by
  have he : dz ((X : Series) ^ m) = 0 := by
    ext j z
    rw [coeff_dz, coeff_X_pow]
    split <;> simp
  have hL : euler ((X : Series) ^ m) = C (fun _ ↦ (m : ℂ)) * X ^ m := by
    ext j z
    rw [coeff_euler, coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · subst j
      rfl
    · simp
  unfold bracket
  rw [hL, he, mul_zero, zero_sub, mul_neg]
  have hc : (C (fun _ : ℂ ↦ kappa⁻¹ * (m : ℂ)) : Series) =
      C (fun _ : ℂ ↦ kappa⁻¹) * C (fun _ : ℂ ↦ (m : ℂ)) := map_mul C _ _
  rw [hc]
  ring

private theorem poleBracket_X_pow (m : ℕ) (H F : Series) (hF : Entire F) :
    poleBracket m H (X ^ m * F) = X ^ m * bracket H F := by
  rw [poleBracket_leibniz m (entireSeries.pow_mem entire_X m) hF, bracket_X_pow]
  unfold poleBracket
  ring

private theorem poleBracket_iterate_X_pow (m : ℕ) (hH : Entire H) (hF : Entire F) (j : ℕ) :
    (poleBracket m H)^[j] (X ^ m * F) = X ^ m * (bracket H)^[j] F := by
  have hE (j : ℕ) : Entire ((bracket H)^[j] F) := by
    have hh := entire_iterate_poleBracket 0 j hH hF
    rwa [show poleBracket 0 H = bracket H from funext (poleBracket_zero H)] at hh
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, poleBracket_X_pow m _ _ (hE j)]

private theorem flow_pow (hH : Entire H) (hF : Entire F) (hH₀ : EqBelow 1 H 0)
    (n : ℕ) : flow H (F ^ n) = (flow H F)^n := by
  induction n with
  | zero =>
    have h1 : flow H 1 = 1 := by
      ext k z
      rw [flow, coeff_mk, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ k))]
      · simp
      · intro j _ hj
        have h : (bracket H)^[j] (1 : Series) = 0 := by
          obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
          have h1 := congrArg Subtype.val ((hamiltonianDerivation ⟨H,hH⟩).map_one_eq_zero)
          have h0 := congrArg Subtype.val (map_zero (hamiltonianDerivation ⟨H,hH⟩))
          rw [hamiltonianDerivation_apply] at h1 h0
          rw [Function.iterate_succ_apply, show bracket H 1 = 0 from h1]
          exact Function.iterate_fixed (show bracket H 0 = 0 from h0) j
        simp [h]
    simpa only [pow_zero] using h1
  | succ n ih =>
    rw [pow_succ, flow_mul hH (entireSeries.pow_mem hF n) hF hH₀, ih, pow_succ]

/-- Clearing a pole before or after a wall flow gives the same numerator.
The wall image of the transverse coordinate records the changing denominator. -/
theorem poleFlow_clear (m : ℕ) (hH : Entire H) (hF : Entire F) (hH₀ : EqBelow 1 H 0) :
    (flow H X) ^ m * poleFlow m H F = X ^ m * flow H F := by
  rw [← flow_pow hH entire_X hH₀, ← poleFlow_mul m hH (entireSeries.pow_mem entire_X m) hF hH₀]
  ext k z
  rw [poleFlow, coeff_mk]
  simp_rw [poleBracket_iterate_X_pow m hH hF, coeff_X_pow_mul']
  by_cases hk : m ≤ k
  · simp only [hk, ↓reduceIte, flow, coeff_mk]
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have h := bracket_iterate_order hH₀ (eqBelow_zero F 0) j (k-m) (by
      simp only [mem_range] at hj
      omega)
    rw [h, map_zero]
    simp
  · simp [hk]

def poleProduct {d : Data} (h : Walls d) (ss : List ℚ) (m : ℕ) (F : Series) : Series :=
  ss.foldr (fun s ↦ poleFlow m (wall h s)) F

theorem entire_poleProduct {d : Data} (h : Walls d) (ss : List ℚ) (m : ℕ)
    (hF : Entire F) : Entire (poleProduct h ss m F) := by
  induction ss with
  | nil => exact hF
  | cons s ss ih => exact entire_poleFlow m (entire_wall h s) ih

theorem poleProduct_clear {d : Data} (h : Walls d) (ss : List ℚ) (m : ℕ)
    (hF : Entire F) :
    (wallProduct h ss X) ^ m * poleProduct h ss m F = X ^ m * wallProduct h ss F := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change (wallFlow h s (wallProduct h ss X)) ^ m *
      poleFlow m (wall h s) (poleProduct h ss m F) = X ^ m * wallFlow h s (wallProduct h ss F)
    have hW := entire_wall h s
    have hW₀ := wall_positive h s
    have hX := entire_wallProduct h ss entire_X
    have hp := entire_poleProduct h ss m hF
    have hf := entire_wallProduct h ss hF
    have hc (G : Series) (hG : Entire G) :
        poleFlow m (wall h s) (X ^ m * G) = X ^ m * flow (wall h s) G := by
      rw [poleFlow_mul m hW (entireSeries.pow_mem entire_X m) hG hW₀,
        flow_pow hW entire_X hW₀, poleFlow_clear m hW hG hW₀]
    rw [wallFlow_eq_flow, wallFlow_eq_flow, ← flow_pow hW hX hW₀,
      ← poleFlow_mul m hW (entireSeries.pow_mem hX m) hp hW₀, ih, hc _ hf]

theorem EqBelow.poleFlow {H : Series} {k : ℕ} (h : EqBelow k F G) :
    EqBelow k (EllipticNeighborhoods.poleFlow m H F) (EllipticNeighborhoods.poleFlow m H G) := by
  have hh (j : ℕ) : EqBelow k ((poleBracket m H)^[j] F) ((poleBracket m H)^[j] G) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      unfold poleBracket
      exact ((EqBelow.refl H).bracket ih).add ((EqBelow.refl _).mul ih)
  intro k hk
  funext z
  simp only [EllipticNeighborhoods.poleFlow, coeff_mk]
  exact sum_congr rfl fun j _ ↦ by rw [hh j k hk]

theorem poleFlow_identity {H : Series} {k : ℕ} (hH : EqBelow k H 0) :
    EqBelow k (poleFlow m H F) F := by
  have hh (j : ℕ) (hj : j ≠ 0) : EqBelow k ((poleBracket m H)^[j] F) 0 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Function.iterate_succ_apply']
    simpa only [add_zero] using poleBracket_order m hH (eqBelow_zero _ _)
  intro j hj
  funext z
  rw [poleFlow, coeff_mk, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ j))]
  · simp
  · intro l _ hl
    rw [hh l hl j hj, map_zero]
    exact zero_div _

private theorem poleProduct_filter {d : Data} (h : Walls d) (m k : ℕ)
    [DecidablePred (activeSlope k)] (ss : List ℚ) (F : Series) :
    EqBelow k (poleProduct h ss m F)
      (poleProduct h (ss.filter fun s ↦ decide (activeSlope k s)) m F) := by
  induction ss with
  | nil => exact EqBelow.refl _
  | cons s ss ih =>
    by_cases hs : activeSlope k s
    · simpa only [poleProduct, List.foldr_cons, List.filter_cons, decide_eq_true hs,
        ite_eq_left] using ih.poleFlow (m := m) (H := wall h s)
    · have hskip : EqBelow k (poleFlow m (wall h s) (poleProduct h ss m F)) (poleProduct h ss m F) :=
        poleFlow_identity (wall_inactive_order h hs)
      simp only [poleProduct, List.foldr_cons, List.filter_cons, decide_eq_false hs]
      exact hskip.trans ih

theorem poleProduct_eqBelow_of_active_mem {d : Data} (h : Walls d) (m : ℕ)
    {k : ℕ} {ss tt : List ℚ} (hs : ss.Pairwise (· < ·)) (ht : tt.Pairwise (· < ·))
    (hmem : ∀ s : ℚ, activeSlope k s → (s ∈ ss ↔ s ∈ tt)) :
    EqBelow k (poleProduct h ss m F) (poleProduct h tt m F) := by
  classical
  let active (s : ℚ) := decide (activeSlope k s)
  have he : ss.filter active = tt.filter active := by
    apply (hs.filter active).eq_of_mem_iff (ht.filter active)
    intro s
    simp only [List.mem_filter, active, decide_eq_true_eq]
    exact and_congr_left (hmem s)
  have h₁ := poleProduct_filter h m k ss F
  have h₂ := poleProduct_filter h m k tt F
  change EqBelow k (poleProduct h ss m F) (poleProduct h (ss.filter active) m F) at h₁
  rw [he] at h₁
  exact h₁.trans h₂.symm

theorem PeriodicSeries.mul {F G : Series} (d : Data) (hF : PeriodicSeries F) (hG : PeriodicSeries G) :
    PeriodicSeries (F * G) := by
  apply (PeriodicSeries.deck_iff (d := d)).mpr
  rw [deck_mul, PeriodicSeries.deck_iff.mp hF, PeriodicSeries.deck_iff.mp hG]

theorem PeriodicSeries.onLog (F : Series) : PeriodicSeries (onLog F) := by
  intro j z
  have he : Complex.exp kappa = 1 := Complex.exp_two_pi_mul_I
  simp only [EllipticNeighborhoods.onLog, coeff_mk, mul_add, Complex.exp_add, he, mul_one]

theorem PeriodicSeries.poleFlow {H F : Series} (d : Data) (m : ℕ)
    (hH : PeriodicSeries H) (hF : PeriodicSeries F) :
    PeriodicSeries (poleFlow m H F) := by
  have hh (j : ℕ) : PeriodicSeries ((EllipticNeighborhoods.poleBracket m H)^[j] F) := by
    induction j with
    | zero => exact hF
    | succ j ih => rw [Function.iterate_succ_apply']; exact hH.poleBracket d ih
  intro j z
  simp only [EllipticNeighborhoods.poleFlow, coeff_mk]
  exact sum_congr rfl fun k _ ↦ by rw [hh k j z]

theorem PeriodicSeries.poleProduct {d : Data} (h : Walls d) (ss : List ℚ) (m : ℕ)
    (hF : PeriodicSeries F) : PeriodicSeries (poleProduct h ss m F) := by
  induction ss with
  | nil => exact hF
  | cons s ss ih => exact (PeriodicSeries.wall h s).poleFlow d m ih

theorem transverseCT_poleProduct {d : Data} (h : Walls d) (ss : List ℚ) (m : ℕ)
    (hF : Entire F) (pF : PeriodicSeries F) :
    transverseCT m (poleProduct h ss m F) = transverseCT m F := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change transverseCT m (poleFlow m (wall h s) (poleProduct h ss m F)) = _
    rw [transverseCT_poleFlow d m (entire_wall h s) (entire_poleProduct h ss m hF)
      (PeriodicSeries.wall h s) (PeriodicSeries.poleProduct h ss m pF), ih]

theorem poleProduct_mul {d : Data} (h : Walls d) (ss : List ℚ) (m : ℕ)
    (hF : Entire F) (hG : Entire G) :
    poleProduct h ss m (F*G) = wallProduct h ss F * poleProduct h ss m G := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change poleFlow m (wall h s) (poleProduct h ss m (F*G)) =
      wallFlow h s (wallProduct h ss F) * _
    rw [ih, wallFlow_eq_flow, poleFlow_mul m (entire_wall h s)
      (entire_wallProduct h ss hF) (entire_poleProduct h ss m hG) (wall_positive h s)]
    rfl

theorem wallFlow_sameSlope {d : Data} (h ξ : Walls d) (s : ℚ) :
    wallFlow h s (wall ξ s) = wall ξ s := by
  rw [wallFlow_eq_flow]
  ext k z
  rw [flow, coeff_mk, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ k))]
  · simp
  · intro j _ hj
    have hh : (bracket (wall h s))^[j] (wall ξ s) = 0 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [Function.iterate_succ_apply, bracket_walls_same_slope]
      have h0 := congrArg Subtype.val (map_zero (hamiltonianDerivation ⟨wall h s, entire_wall h s⟩))
      rw [hamiltonianDerivation_apply] at h0
      exact Function.iterate_fixed (show bracket (wall h s) 0 = 0 from h0) j
    simp [hh]

theorem transverseCT_eq_of_eqBelow {m : ℕ} (h : EqBelow (m+1) F G) :
    transverseCT m F = transverseCT m G := by
  unfold transverseCT
  rw [h m (Nat.lt_succ_self m)]

theorem transverseCT_sum {ι : Type*} (ss : Finset ι) {Fs : ι → Series}
    (hF : ∀ i ∈ ss, Entire (Fs i)) (m : ℕ) :
    transverseCT m (∑ i ∈ ss, Fs i) = ∑ i ∈ ss, transverseCT m (Fs i) := by
  unfold transverseCT
  simp only [map_sum, Finset.sum_apply]
  apply intervalIntegral.integral_finsetSum
  intro i hi
  exact ((continuous_iff_continuousAt.mpr fun z ↦ (hF i hi m z).continuousAt).comp
    Complex.continuous_ofReal).intervalIntegrable _ _

end EllipticNeighborhoods
