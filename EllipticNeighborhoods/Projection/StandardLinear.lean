module

public import EllipticNeighborhoods.Projection.StandardExistence

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Set Series
open scoped Topology Manifold

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {h : Walls d} {μ : ℝ}
  {S : Surface d}

/-- Raise the allowed pole bound while keeping the same germ. -/
def raisePole {m n : ℕ} (hmn : m ≤ n) : Am S m →ₗ[ℂ] Am S n :=
  Submodule.inclusion (poles_mono hmn)

theorem Numerator.add {i : Patch S} {m : ℕ} {a b : Am S m}
    {u v : Plane → ℂ} (hu : Numerator i a u) (hv : Numerator i b v) :
    Numerator i (a + b) (u + v) := by
  obtain ⟨f, hf, hfu, eu⟩ := hu
  obtain ⟨g, hg, hgv, ev⟩ := hv
  refine ⟨f + g, ?_, hfu.add hgv, fun z hz ↦ ?_⟩
  · rw [Filter.Germ.coe_add, hf, hg]
    rfl
  · filter_upwards [eu z hz, ev z hz] with q hq hq' ht
    simp only [Pi.add_apply, mul_add, hq ht, hq' ht]

theorem Numerator.smul {i : Patch S} {m : ℕ} {a : Am S m}
    {u : Plane → ℂ} (hu : Numerator i a u) (c : ℂ) :
    Numerator i (c • a) (c • u) := by
  obtain ⟨f, hf, hfu, eu⟩ := hu
  refine ⟨c • f, ?_, (analyticOnNhd_const (v := c)).smul hfu, fun z hz ↦ ?_⟩
  · rw [Filter.Germ.coe_smul, hf]
    rfl
  · filter_upwards [eu z hz] with q hq ht
    simp only [Pi.smul_apply, smul_eq_mul, ← hq ht, mul_left_comm]

theorem Numerator.raise {i : Patch S} {m n : ℕ} {a : Am S m}
    {u : Plane → ℂ} (hu : Numerator i a u) (hmn : m ≤ n) :
    Numerator i (raisePole hmn a) (Prod.snd ^ (n - m) * u) := by
  obtain ⟨f, hf, hfu, eu⟩ := hu
  refine ⟨f, hf, analyticOnNhd_snd.pow (n - m) |>.mul hfu, fun z hz ↦ ?_⟩
  filter_upwards [eu z hz] with q hq ht
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [← hq ht, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmn]

private def logComp : (ℂ → ℂ) →+* (ℂ → ℂ) where
  toFun f z := f (Complex.exp (kappa * z))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem onLog_eq_map (F : Series) : onLog F = PowerSeries.map logComp F := by
  ext j z
  rw [onLog, coeff_mk, coeff_map]
  rfl

theorem onLog_add (F G : Series) : onLog (F + G) = onLog F + onLog G := by
  simp only [onLog_eq_map, map_add]

theorem onLog_smul (c : ℂ) (F : Series) : onLog (c • F) = C (fun _ ↦ c) * onLog F := by
  ext j z
  simp [onLog, coeff_C_mul]

theorem onLog_pow_X_mul (l : ℕ) (F : Series) :
    onLog ((X : Series) ^ l * F) = X ^ l * onLog F := by
  simp only [onLog_eq_map, map_mul, map_pow, map_X]

private theorem onLog_analytic {F : Series} (hF : hol {0}ᶜ F) (z : ℂ) :
    onLog F ∈ coeffsAnalytic z := by
  intro k
  rw [onLog, coeff_mk]
  exact ((hF k).analyticAt (isOpen_compl_singleton.mem_nhds (Complex.exp_ne_zero _))).comp_of_eq
    (by fun_prop) rfl

private theorem hol_add {U : Set ℂ} {F G : Series} (hF : hol U F) (hG : hol U G) :
    hol U (F + G) := fun j ↦ by
  rw [map_add]
  exact (hF j).add (hG j)

private theorem ChartMap.act_congr {P Q : ChartMap} {z : ℂ} {F : Series}
    (hZ : sameAt z P.Z Q.Z) (hR : sameAt z P.R Q.R) :
    sameAt z (P.act F) (Q.act F) := by
  intro j
  have hX : AgreeBelow z (j + 1) (X : Series) X := fun _ _ ↦ rfl
  exact AgreeBelow.pull (m := j + 1) (by omega)
    (fun k _ ↦ hZ k) (hX.mul (fun k _ ↦ hR k)) F j (Nat.lt_succ_self _)

theorem StandardExpansion.chart_eq (hΩ : Normalized g Ω) {B : g.Chart → ChartMap}
    (hB : LocalStandard g Ω h μ B) {m : ℕ} {a : Am g.S m} {F : Series}
    (hF : StandardExpansion g Ω h μ a F) (i : g.Chart) {u : Plane → ℂ}
    (hu : Numerator i a u) :
    sameOn i.U ((B i).act (onLog F)) ((B i).R ^ m * jet u) := by
  obtain ⟨_, _, B', hB', h'⟩ := hF
  obtain ⟨v, hv, he⟩ := h' i
  have hs := (hB.unique hΩ hB').2 i
  intro z hz j
  rw [ChartMap.act_congr (hs.1 z hz) (hs.2 z hz) j, he z hz j]
  have hR : AgreeBelow z (j + 1) (B' i).R (B i).R := fun k _ ↦ (hs.2 z hz k).symm
  have hU : AgreeBelow z (j + 1) (jet v) (jet u) :=
    fun k _ ↦ jet_congr (numerator_unique hv hu hz) k
  exact ((hR.pow m).mul hU) j (Nat.lt_succ_self _)

theorem StandardExpansion.leading_coeff (hΩ : Normalized g Ω) {B : g.Chart → ChartMap}
    (hB : LocalStandard g Ω h μ B) {m : ℕ} {a : Am g.S m} {F : Series}
    (hF : StandardExpansion g Ω h μ a F) (i : g.Chart) {u : Plane → ℂ}
    (hu : Numerator i a u) {z : ℂ} (hz : z ∈ i.U) :
    coeff 0 (onLog F) z = u (z, 0) / conormal g i z ^ m := by
  have he := hF.chart_eq hΩ hB i hu z hz 0
  rw [ChartMap.act, coeff_zero_pull, hB.1.Z0 i hz,
    coeff_zero_eq_constantCoeff_apply ((B i).R ^ m * jet u),
    map_mul, map_pow, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    Pi.mul_apply, Pi.pow_apply, hB.1.R0 i hz, coeff_jet_zero, inv_pow] at he
  rwa [div_eq_inv_mul]

private def chartPull {B : g.Chart → ChartMap} (i : g.Chart) (z : ℂ) :=
  pullHom (B i).Z (X * (B i).R) z (by simp)

private theorem StandardExpansion.add (hΩ : Normalized g Ω)
    {m : ℕ} {a b : Am g.S m} {F G : Series}
    (hF : StandardExpansion g Ω h μ a F) (hG : StandardExpansion g Ω h μ b G) :
    StandardExpansion g Ω h μ (a + b) (F + G) := by
  obtain ⟨B, hB, _⟩ := hF.2.2
  refine ⟨hol_add hF.1 hG.1, fun k ↦ by simp [hF.2.1, hG.2.1], B, hB, fun i ↦ ?_⟩
  obtain ⟨f, hf, hfu⟩ := a.property
  obtain ⟨u, hu⟩ := hfu i
  obtain ⟨q, hq, hqv⟩ := b.property
  obtain ⟨v, hv⟩ := hqv i
  have hnu : Numerator i a u := ⟨f, hf, hu⟩
  have hnv : Numerator i b v := ⟨q, hq, hv⟩
  refine ⟨u + v, hnu.add hnv, fun z hz ↦ ?_⟩
  have hFu := evaluate_eq_iff.mpr (hF.chart_eq hΩ hB i hnu z hz)
  have hGv := evaluate_eq_iff.mpr (hG.chart_eq hΩ hB i hnv z hz)
  let L : coeffsAnalytic (coeff 0 (B i).Z z) := ⟨onLog F, onLog_analytic hF.1 _⟩
  let M : coeffsAnalytic (coeff 0 (B i).Z z) := ⟨onLog G, onLog_analytic hG.1 _⟩
  have hjet : evaluate z (jet (u + v)) = evaluate z (jet u) + evaluate z (jet v) := by
    ext k
    simp only [coeff_evaluate, map_add, coeff_evaluate, jet, coeff_mk]
    rw [show (fun t ↦ (u + v) (z, t)) = (fun t ↦ u (z, t)) + (fun t ↦ v (z, t)) from rfl,
      iteratedDeriv_add (hu.1 (z, 0) ⟨hz, rfl⟩).curry_right.contDiffAt
        (hv.1 (z, 0) ⟨hz, rfl⟩).curry_right.contDiffAt, add_div]
  apply evaluate_eq_iff.mp
  rw [onLog_add, map_mul, hjet, mul_add, ← map_mul, ← map_mul, ← hFu, ← hGv]
  exact map_add (chartPull (B := B) i z) L M

private theorem StandardExpansion.smul (hΩ : Normalized g Ω)
    {m : ℕ} {a : Am g.S m} {F : Series} (hF : StandardExpansion g Ω h μ a F) (c : ℂ) :
    StandardExpansion g Ω h μ (c • a) (c • F) := by
  obtain ⟨B, hB, _⟩ := hF.2.2
  refine ⟨fun k ↦ by rw [coeff_smul]; exact (hF.1 k).const_smul c,
    fun k ↦ by simp [hF.2.1], B, hB, fun i ↦ ?_⟩
  obtain ⟨f, hf, hfu⟩ := a.property
  obtain ⟨u, hu⟩ := hfu i
  have hnu : Numerator i a u := ⟨f, hf, hu⟩
  refine ⟨c • u, hnu.smul c, fun z hz ↦ ?_⟩
  let L : coeffsAnalytic (coeff 0 (B i).Z z) := ⟨onLog F, onLog_analytic hF.1 _⟩
  let D : coeffsAnalytic (coeff 0 (B i).Z z) := constant (fun _ ↦ c) analyticAt_const
  have hFu := evaluate_eq_iff.mpr (hF.chart_eq hΩ hB i hnu z hz)
  have he : chartPull i z D = C c := by
    change evaluate z (pull (B i).Z (X * (B i).R) (C (fun _ ↦ c))) = C c
    rw [pull_scalar]
    exact map_C _ _
  have hjet : evaluate z (jet (c • u)) = C c * evaluate z (jet u) := by
    ext k
    simp only [coeff_C_mul, coeff_evaluate, jet, coeff_mk]
    rw [show (fun t ↦ (c • u) (z, t)) = (fun t ↦ c * u (z, t)) from rfl,
      iteratedDeriv_const_mul_field]
    ring
  apply evaluate_eq_iff.mp
  rw [onLog_smul, map_mul, hjet, mul_left_comm, ← map_mul, ← hFu]
  change chartPull i z (D * L) = C c * chartPull i z L
  rw [map_mul, he]

theorem StandardExpansion.raise {m n : ℕ} {a : Am g.S m} {F : Series}
    (hF : StandardExpansion g Ω h μ a F) (hmn : m ≤ n) :
    StandardExpansion g Ω h μ (raisePole hmn a) ((X : Series) ^ (n - m) * F) := by
  obtain ⟨hhol, h0, B, hB, hs⟩ := hF
  refine ⟨?_, ?_, B, hB, fun i ↦ ?_⟩
  · intro j
    rw [coeff_X_pow_mul']
    split
    · exact hhol _
    · exact differentiableOn_const (c := (0 : ℂ))
  · intro j
    rw [coeff_X_pow_mul']
    split
    · exact h0 _
    · rfl
  · obtain ⟨u, hu, he⟩ := hs i
    refine ⟨Prod.snd ^ (n - m) * u, hu.raise hmn, fun z hz ↦ ?_⟩
    have hju := evaluate_eq_iff.mpr (he z hz)
    let L : coeffsAnalytic (coeff 0 (B i).Z z) := ⟨onLog F, onLog_analytic hhol _⟩
    let V : coeffsAnalytic (coeff 0 (B i).Z z) := transverse
    have eV : chartPull i z V = evaluate z ((X : Series) * (B i).R) :=
      evaluate_eq_iff.mpr (fun k ↦ congrFun (congrArg (coeff k) (B i).act_X) z)
    obtain ⟨f, hf, hfu⟩ := hu
    have ejet : evaluate z (jet (Prod.snd ^ (n - m) * u)) =
        (X : ℂ⟦X⟧) ^ (n - m) * evaluate z (jet u) := by
      rw [jet_mul (analyticAt_snd.pow _) (hfu.1 (z, 0) ⟨hz, rfl⟩),
        evaluate_jet_pow analyticAt_snd, jet_snd,
        show evaluate z (X : Series) = X from map_X _]
    apply evaluate_eq_iff.mp
    rw [onLog_pow_X_mul]
    change chartPull i z (V ^ (n - m) * L) =
      evaluate z ((B i).R ^ n * jet (Prod.snd ^ (n - m) * u))
    rw [map_mul, map_pow, eV, show chartPull i z L = _ from hju]
    simp only [map_mul, map_pow, ejet, show evaluate z (X : Series) = X from map_X _, mul_pow]
    rw [mul_assoc, ← mul_assoc ((evaluate z) (B i).R ^ (n - m)), ← pow_add,
      Nat.sub_add_cancel hmn]
    ac_rfl

/-- The unique standard expansion depends linearly on the pole germ. -/
def standardSeries (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h) (m : ℕ) (μ : ℝ) :
    Am g.S m →ₗ[ℂ] Series where
  toFun a := (existsUnique_standardExpansion hΩ (hh μ).1 a).exists.choose
  map_add' a b := by
    let exist := existsUnique_standardExpansion hΩ (hh μ).1 (m := m)
    exact (exist (a + b)).exists.choose_spec.unique hΩ
      (((exist a).exists.choose_spec).add hΩ (exist b).exists.choose_spec)
  map_smul' c a := by
    let exist := existsUnique_standardExpansion hΩ (hh μ).1 (m := m)
    exact (exist (c • a)).exists.choose_spec.unique hΩ
      ((exist a).exists.choose_spec.smul hΩ c)

theorem standardSeries_spec (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h) (μ : ℝ)
    {m : ℕ} (a : Am g.S m) :
    StandardExpansion g Ω h μ a (standardSeries hΩ hh m μ a) :=
  (existsUnique_standardExpansion hΩ (hh μ).1 a).exists.choose_spec

theorem standardSeries_raise (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h) (μ : ℝ)
    {m n : ℕ} (hmn : m ≤ n) (a : Am g.S m) :
    standardSeries hΩ hh n μ (raisePole hmn a) =
      (X : Series) ^ (n - m) * standardSeries hΩ hh m μ a :=
  (standardSeries_spec hΩ hh μ (raisePole hmn a)).unique hΩ
    ((standardSeries_spec hΩ hh μ a).raise hmn)

/-- Assemble the scalar and height-bounded positive coefficients of a projection. -/
def ofHeight (d : Data) (m : ℕ) (c : ℂ) (w : Walls d) : Sections d :=
  (c, DFinsupp.mk (Finset.range (m + 1)) fun k ↦ w k.val)

theorem ofHeight_apply_le {c : ℂ} {w : Walls d} {m k : ℕ} (hk : k ≤ m) :
    (ofHeight d m c w).2 k = w k := by
  simp only [ofHeight, DFinsupp.mk_of_mem (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))]

theorem ofHeight_mem (d : Data) (m : ℕ) (c : ℂ) (w : Walls d) :
    ofHeight d m c w ∈ Height d m := by
  intro k hk
  simp only [ofHeight, DFinsupp.mk_of_notMem (show k ∉ Finset.range (m + 1) by simp; omega)]

private theorem circleIntegrable_coeff {F : Series} (hF : hol {0}ᶜ F) (k : ℕ) :
    CircleIntegrable (coeff k F) 0 1 := by
  have hs : Metric.sphere (0 : ℂ) 1 ⊆ {0}ᶜ := by
    rintro x hx
    change x ≠ 0
    rintro rfl
    simp at hx
  exact ((hF k).continuousOn.mono hs).circleIntegrable zero_le_one

def standardEntry (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h)
    {m : ℕ} (a : Am g.S m) (k : ℕ) (j : Fin (d.n * k)) : ℂ :=
  Complex.exp (-kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * k)) *
    TauCeti.circleLaurentCoeff (coeff (m - k) (standardSeries hΩ hh m ((j.val : ℝ) / k) a))
      0 1 j.val

def standardValue (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h)
    {m : ℕ} (a : Am g.S m) : Sections d :=
  ofHeight d m (TauCeti.circleLaurentCoeff (coeff m (standardSeries hΩ hh m 0 a)) 0 1 0)
    (standardEntry hΩ hh a)

private theorem standardValue_fst (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h)
    {m : ℕ} (a : Am g.S m) :
    (standardValue hΩ hh a).1 =
      TauCeti.circleLaurentCoeff (coeff m (standardSeries hΩ hh m 0 a)) 0 1 0 := rfl

private theorem standardValue_snd (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h)
    {m k : ℕ} (a : Am g.S m) (hk : k ≤ m) (j : Fin (d.n * k)) :
    (standardValue hΩ hh a).2 k j = standardEntry hΩ hh a k j :=
  congrFun (ofHeight_apply_le hk) j

/-- The standard projection uses the expansion at the prescribed cut for each coefficient. -/
def standardProjection (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h) : Projection g.S :=
  fun m ↦ {
    toFun := standardValue hΩ hh
    map_add' := fun a b ↦ by
      apply Prod.ext
      · simp only [standardValue_fst, Prod.fst_add, map_add]
        exact TauCeti.circleLaurentCoeff_add
          (circleIntegrable_coeff (standardSeries_spec hΩ hh 0 a).1 _)
          (circleIntegrable_coeff (standardSeries_spec hΩ hh 0 b).1 _) _
      · ext k j
        by_cases hk : k ≤ m
        · simp only [Prod.snd_add, DFinsupp.add_apply, Pi.add_apply, standardValue_snd _ _ _ hk,
            standardEntry, map_add]
          let ν := (j.val : ℝ) / k
          let f := coeff (m - k) (standardSeries hΩ hh m ν a)
          let g := coeff (m - k) (standardSeries hΩ hh m ν b)
          have he : TauCeti.circleLaurentCoeff (f + g) 0 1 j.val =
              TauCeti.circleLaurentCoeff f 0 1 j.val + TauCeti.circleLaurentCoeff g 0 1 j.val :=
            TauCeti.circleLaurentCoeff_add
              (circleIntegrable_coeff (standardSeries_spec hΩ hh ν a).1 _)
              (circleIntegrable_coeff (standardSeries_spec hΩ hh ν b).1 _) _
          rw [he, mul_add]
        · have hz := ofHeight_mem d m
          simp only [Prod.snd_add, standardValue, DFinsupp.add_apply,
            hz _ _ k (Nat.lt_of_not_ge hk), Pi.zero_apply, add_zero]
    map_smul' := fun c a ↦ by
      apply Prod.ext
      · change (standardValue hΩ hh (c • a)).1 = c • (standardValue hΩ hh a).1
        simp only [standardValue_fst, map_smul, coeff_smul]
        exact TauCeti.circleLaurentCoeff_smul _ _ _ _ _
      · ext k j
        change (standardValue hΩ hh (c • a)).2 k j = c • (standardValue hΩ hh a).2 k j
        by_cases hk : k ≤ m
        · simp only [standardValue_snd _ _ _ hk, standardEntry, map_smul, coeff_smul]
          have he (f : ℂ → ℂ) : TauCeti.circleLaurentCoeff (c • f) 0 1 j.val =
              c • TauCeti.circleLaurentCoeff f 0 1 j.val :=
            TauCeti.circleLaurentCoeff_smul _ _ _ _ _
          rw [he]
          simp [smul_eq_mul, mul_left_comm]
        · have hz := ofHeight_mem d m
          simp only [standardValue, hz _ _ k (Nat.lt_of_not_ge hk), Pi.zero_apply, smul_zero] }

theorem standardProjection_spec (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h)
    {m : ℕ} (a : Am g.S m) :
    StandardProjection g Ω h a (standardProjection hΩ hh m a) := by
  refine ⟨ofHeight_mem d m _ _, fun μ ↦ ⟨existsUnique_standardExpansion hΩ (hh μ).1 a, ?_⟩⟩
  intro F hF
  rw [hF.unique hΩ (standardSeries_spec hΩ hh μ a)]
  exact ⟨fun hμ ↦ hμ ▸ rfl, fun k _ hk j hμ ↦ hμ ▸ standardValue_snd hΩ hh a hk j⟩

theorem standardProjection_raise (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h)
    {m n : ℕ} (hmn : m ≤ n) (a : Am g.S m) :
    standardProjection hΩ hh n (raisePole hmn a) = standardProjection hΩ hh m a := by
  have he (k : ℕ) (μ : ℝ) (hk : k ≤ m) :
      coeff (n - k) (standardSeries hΩ hh n μ (raisePole hmn a)) =
        coeff (m - k) (standardSeries hΩ hh m μ a) := by
    rw [standardSeries_raise hΩ hh μ hmn, coeff_X_pow_mul',
      ite_eq_left (show n - m ≤ n - k by omega), show n - k - (n - m) = m - k by omega]
  apply Prod.ext
  · change (standardValue hΩ hh (raisePole hmn a)).1 = (standardValue hΩ hh a).1
    rw [standardValue_fst, standardValue_fst]
    rw [show coeff n (standardSeries hΩ hh n 0 (raisePole hmn a)) =
      coeff m (standardSeries hΩ hh m 0 a) by simpa only [Nat.sub_zero] using he 0 0 (Nat.zero_le m)]
  · ext k j
    change (standardValue hΩ hh (raisePole hmn a)).2 k j = (standardValue hΩ hh a).2 k j
    by_cases hk : k ≤ m
    · rw [standardValue_snd hΩ hh _ (hk.trans hmn), standardValue_snd hΩ hh _ hk]
      simp only [standardEntry, he k _ hk]
    · rw [show (standardValue hΩ hh a).2 k j = 0 from
        congrFun (ofHeight_mem d m _ _ k (Nat.lt_of_not_ge hk)) j]
      by_cases hk' : k ≤ n
      · rw [standardValue_snd hΩ hh _ hk']
        simp only [standardEntry, standardSeries_raise hΩ hh _ hmn, coeff_X_pow_mul',
          ite_eq_right (show ¬ n - m ≤ n - k by omega)]
        rw [show (0 : ℂ → ℂ) = fun _ ↦ (0 : ℂ) from rfl, TauCeti.circleLaurentCoeff_zero, mul_zero]
      · exact congrFun (ofHeight_mem d n _ _ k (Nat.lt_of_not_ge hk')) j

theorem standardProjection_coherent (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h) :
    Coherent (standardProjection hΩ hh) := by
  intro m n a b hab
  rcases le_total m n with hmn | hnm
  · have hb : raisePole hmn a = b := Subtype.ext hab
    rw [← hb, standardProjection_raise hΩ hh hmn]
  · have ha : raisePole hnm b = a := Subtype.ext hab.symm
    rw [← ha, standardProjection_raise hΩ hh hnm]

end EllipticNeighborhoods
