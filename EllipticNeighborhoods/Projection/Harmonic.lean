module

public import EllipticNeighborhoods.Formal.Evaluate
public import EllipticNeighborhoods.Projection.Poles
public import EllipticNeighborhoods.Geometry.Coordinates
public import EllipticNeighborhoods.Geometry.CoverSections
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! Local comparison and leading coefficients of the harmonic expansion. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter TopologicalSpace TauCeti.holomorphicStructureSheaf
open scoped Topology Manifold ContDiff

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {p : Candidate g} {S : Surface d}

theorem represents_congr {i : Patch S} {W : Opens d.E}
    {hw : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)}
    {u v : Plane → ℂ} {F : Formal S W}
    (huv : ∀ z ∈ i.U, u =ᶠ[𝓝 (z, (0 : ℂ))] v) (hF : Represents i hw u F) :
    Represents i hw v F := by
  intro z hz
  obtain ⟨a, ha, he⟩ := hF z hz
  refine ⟨a, ha.trans (Filter.Germ.coe_eq.mpr ?_), he⟩
  have hc : Tendsto (i.e : S.M → Plane) (𝓝 (S.ι (d.proj z))) (𝓝 (z, (0 : ℂ))) := by
    rw [← i.axis z hz]
    exact (i.e.continuousAt (i.src z hz)).tendsto
  exact hc.eventually (huv z hz)

theorem HarmonicExpansion.chart_eq {m : ℕ} {a : Am g.S m} {F : Series}
    (hF : HarmonicExpansion g p a F) (i : g.Chart) {u : Plane → ℂ}
    (hu : Numerator i a u) {U : Formal g.S i.image}
    (hU : Represents i i.mapsTo u U) :
    Series.sameOn i.U (p.R i ^ m * F) (p.read U) := by
  obtain ⟨W, hw, hW, v, T, V, hv, hT, hV, he⟩ := hF.2 i
  have hEq : W = i.image := SetLike.coe_injective hW
  subst W
  have hT' := represents_unique rfl hT i.fiberRep
  have hV' := represents_unique rfl
    (represents_congr (fun z hz ↦ numerator_unique hv hu hz) hV) hU
  rw [hT', hV'] at he
  exact he

theorem HarmonicExpansion.unique {m : ℕ} {a : Am g.S m} {F G : Series}
    (hp : IsHarmonic g Ω p) (hF : HarmonicExpansion g p a F) (hG : HarmonicExpansion g p a G) :
    F = G := by
  ext j z
  obtain ⟨i, hz⟩ := patch_cover g.S z
  obtain ⟨f, hf, he⟩ := a.property
  obtain ⟨u, hu⟩ := he i
  obtain ⟨U, hU, -⟩ := represents_existsUnique i hu.1
  have eF := hF.chart_eq i (show Numerator i a u from ⟨f, hf, hu⟩) hU
  have eG := hG.chart_eq i (show Numerator i a u from ⟨f, hf, hu⟩) hU
  have heq : evaluateSeries z (p.R i) ^ m * evaluateSeries z F =
      evaluateSeries z (p.R i) ^ m * evaluateSeries z G := by
    rw [← map_pow, ← map_mul, ← map_mul]
    ext n
    rw [coeff_evaluateSeries, coeff_evaluateSeries, eF z hz n, eG z hz n]
  have hR : evaluateSeries z (p.R i) ≠ 0 := by
    intro he
    have hh := congrArg (coeff 0) he
    rw [coeff_evaluateSeries, Candidate.coeff_R, (hp.chart i).1 z hz, map_zero] at hh
    exact conormal_ne_zero g i hz hh
  have H := congrArg (coeff j) (mul_left_cancel₀ (pow_ne_zero _ hR) heq)
  simpa only [coeff_evaluateSeries] using H

theorem HarmonicExpansion.leading_coeff {m : ℕ} {a : Am g.S m} {F : Series}
    (hp : IsHarmonic g Ω p) (hF : HarmonicExpansion g p a F)
    (i : g.Chart) {u : Plane → ℂ} (hu : Numerator i a u) {z : ℂ} (hz : z ∈ i.U) :
    coeff 0 F z =
      u (z, 0) / (TauCeti.holomorphicGerms.eval z hz (g.c i)) ^ m := by
  obtain ⟨f, hf, hfu⟩ := hu
  obtain ⟨U, hU, -⟩ := represents_existsUnique i hfu.1
  have he := hF.chart_eq i (show Numerator i a u from ⟨f, hf, hfu⟩) hU z hz 0
  rw [coeff_zero_eq_constantCoeff_apply (p.R i ^ m * F), map_mul, map_pow,
    ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    Pi.mul_apply, Pi.pow_apply, Candidate.coeff_R,
    (hp.chart i).1 z hz, hp.constant hU hz] at he
  exact (eq_div_iff (pow_ne_zero _ (conormal_ne_zero g i hz))).mpr
    ((mul_comm _ _).trans he)

theorem Represents.mul {i : Patch S} {W : Opens d.E}
    {hw : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)}
    {f u : Plane → ℂ} {F U : Formal S W}
    (hF : Represents i hw f F) (hU : Represents i hw u U) :
    Represents i hw (f * u) (F * U) := by
  intro z hz
  obtain ⟨a, ha, eF⟩ := hF z hz
  obtain ⟨b, hb, eU⟩ := hU z hz
  refine ⟨a * b, ?_, ?_⟩
  · rw [map_mul, ha, hb, ← Filter.Germ.coe_mul]
    rfl
  · change F.val _ * U.val _ = _
    rw [eF, eU]
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_mul, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, map_mul]

theorem Represents.pow {i : Patch S} {W : Opens d.E}
    {hw : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)}
    {f : Plane → ℂ} {F : Formal S W} (hF : Represents i hw f F) (m : ℕ) :
    Represents i hw (f ^ m) (F ^ m) := by
  intro z hz
  obtain ⟨a, ha, he⟩ := hF z hz
  refine ⟨a ^ m, ?_, ?_⟩
  · rw [map_pow, ha, ← Filter.Germ.coe_pow]
    rfl
  · change F.val _ ^ m = _
    rw [he]
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_pow, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, map_pow]

private theorem patchImage_mono {i j : Patch S} (hU : i.U ≤ j.U) : i.image ≤ j.image := by
  rintro _ ⟨z, hz, rfl⟩
  exact j.mapsTo (hU hz)

private theorem represents_change_restrict {i j : Patch S} (hU : i.U ≤ j.U)
    {f : Plane → ℂ} {F : Formal S j.image}
    (hF : Represents j j.mapsTo f F) :
    Represents i i.mapsTo (f ∘ change i j) (restrict (patchImage_mono hU) F) := by
  intro z hz
  obtain ⟨a, ha, he⟩ := hF z (hU hz)
  refine ⟨a, ha.trans (Filter.Germ.coe_eq.mpr ?_), he⟩
  filter_upwards [i.e.open_source.mem_nhds (i.src z hz)] with y hy
  change f (j.e y) = f (j.e (i.e.symm (i.e y)))
  rw [i.e.left_inv hy]

private theorem numerator_change {i j : Patch S} (hU : i.U ≤ j.U)
    {m : ℕ} {f : S.M → ℂ} {u v : Plane → ℂ} (hu : Clears i m f u) (hv : Clears j m f v)
    {c : Plane → ℂ} (hc : AnalyticOnNhd ℂ c (axis i.U))
    (hc' : ∀ q : Plane, q.2 ≠ 0 → q.2 * c q = (change i j q).2) :
    ∀ z ∈ i.U, v ∘ change i j =ᶠ[𝓝 (z, 0)] c ^ m * u := by
  intro z hz
  have hw : d.shift (0, 0) z ∈ j.U := by simpa [Data.shift] using hU hz
  have hchange : change i j (z, 0) = (z, 0) := by
    simpa [Data.shift] using change_axis i j (0, 0) z hz hw
  have hca := change_analytic i j (0, 0) z hz hw
  refine analytic_eventuallyEq_of_off_axis
    ((hv.1 _ ⟨hU hz, rfl⟩).comp_of_eq hca hchange)
    (((hc _ ⟨hz, rfl⟩).pow m).mul (hu.1 _ ⟨hz, rfl⟩)) ?_
  have hcont : Tendsto (change i j) (𝓝 (z, 0)) (𝓝 (z, 0)) := by
    have hh := hca.continuousAt.tendsto
    rwa [hchange] at hh
  filter_upwards [hcont.eventually (hv.2 z (hU hz)), hu.2 z hz,
    change_inverse_near i j (0, 0) hz hw, eventually_chart_range_iff i hz,
    hcont.eventually (eventually_chart_range_iff j (hU hz))] with q hq hq' hinv h₁ h₂ h0
  have ht : (change i j q).2 ≠ 0 := by
    intro hzero
    exact h0 (h₁.mp (hinv ▸ h₂.mpr hzero))
  change v (change i j q) = c q ^ m * u q
  rw [← hq ht, ← hc' q h0, hinv, ← hq' h0, mul_pow]
  ring

private theorem eval_read_hom {W : Opens d.E} (p : Candidate g)
    {z : ℂ} (hz : z ∈ lifts d W) (F : Formal g.S W) :
    evaluateSeries z (p.read F) =
      PowerSeries.map (Pi.evalRingHom (fun _ : lifts d W ↦ ℂ) ⟨z, hz⟩) (p.φ W F) := by
  ext m
  rw [coeff_evaluateSeries, Candidate.read, coeff_readLocal_of_mem _ hz, coeff_map]
  rfl

theorem eval_read_mul {W : Opens d.E} (p : Candidate g)
    {z : ℂ} (hz : z ∈ lifts d W) (F G : Formal g.S W) :
    evaluateSeries z (p.read (F * G)) =
      evaluateSeries z (p.read F) * evaluateSeries z (p.read G) := by
  simp only [eval_read_hom p hz, map_mul]

theorem eval_read_pow {W : Opens d.E} (p : Candidate g)
    {z : ℂ} (hz : z ∈ lifts d W) (F : Formal g.S W) (m : ℕ) :
    evaluateSeries z (p.read (F ^ m)) = evaluateSeries z (p.read F) ^ m := by
  simp only [eval_read_hom p hz, map_pow]

theorem eval_read_restrict {W V : Opens d.E} (hp : IsHarmonic g Ω p)
    (h : W ≤ V) (F : Formal g.S V) {z : ℂ} (hz : z ∈ lifts d W) :
    evaluateSeries z (p.read (restrict h F)) = evaluateSeries z (p.read F) := by
  ext m
  rw [coeff_evaluateSeries, coeff_evaluateSeries]
  exact hp.compatible W V h F z hz m

theorem eval_T_eq_X_mul_R (hp : IsHarmonic g Ω p) (i : g.Chart)
    {z : ℂ} (hz : z ∈ i.U) :
    evaluateSeries z (p.T i) = X * evaluateSeries z (p.R i) := by
  ext j
  cases j with
  | zero => rw [coeff_evaluateSeries, hp.T_zero i hz]; simp
  | succ j => rw [coeff_succ_X_mul, coeff_evaluateSeries, coeff_evaluateSeries, Candidate.coeff_R]

private theorem represents_narrow_restrict {i : Patch S} {W : Opens ℂ} (h : W ≤ i.U)
    {F : Formal S i.image} {f : Plane → ℂ} (hF : Represents i i.mapsTo f F) :
    Represents (i.narrow h) (i.narrow h).mapsTo f (restrict (i.narrow_image_le h) F) := by
  intro z hz
  exact hF z (h hz)

theorem harmonic_numerator_overlap (hp : IsHarmonic g Ω p) (i j : g.Chart)
    {m : ℕ} {f : g.S.M → ℂ} {u v : Plane → ℂ} (hu : Clears i m f u) (hv : Clears j m f v)
    {U : Formal g.S i.image} {V : Formal g.S j.image}
    (hU : Represents i i.mapsTo u U) (hV : Represents j j.mapsTo v V)
    {z : ℂ} (hz : z ∈ i.U) (hw : z ∈ j.U) :
    ∃ c : ℂ⟦X⟧, evaluateSeries z (p.R j) = evaluateSeries z (p.R i) * c ∧
      evaluateSeries z (p.read V) = c ^ m * evaluateSeries z (p.read U) := by
  let W := i.U ⊓ j.U
  let k := i.narrow (show W ≤ i.U from inf_le_left)
  have hi' : k.U ≤ i.U := inf_le_left
  have hj' : k.U ≤ j.U := inf_le_right
  have hz' : z ∈ k.U := ⟨hz, hw⟩
  let tj : Plane → ℂ := fun q ↦ (change k j q).2
  have hshift (w : ℂ) : d.shift (0, 0) w = w := by simp [Data.shift]
  have htj : AnalyticOnNhd ℂ tj (axis k.U) := by
    rintro ⟨w, t⟩ ⟨hkw, ht⟩
    change t = 0 at ht
    subst t
    exact analyticAt_snd.comp (change_analytic k j (0, 0) w hkw (by simpa only [hshift] using hj' hkw))
  have htj0 (w : ℂ) (hkw : w ∈ k.U) : tj (w, 0) = 0 :=
    congrArg Prod.snd (change_axis k j (0, 0) w hkw (by simpa only [hshift] using hj' hkw))
  obtain ⟨c, hc, hco⟩ := divide_normal htj htj0
  obtain ⟨Csec, hCsec, -⟩ := represents_existsUnique k hc
  have hTi := represents_narrow_restrict hi' i.fiberRep
  have hTj := represents_change_restrict hj' j.fiberRep
  have hUi := represents_narrow_restrict hi' hU
  have hVj := represents_change_restrict hj' hV
  have hRatio : Represents k k.mapsTo (c * Prod.snd)
      (restrict (patchImage_mono hj') j.fiberSection) := by
    apply represents_congr (u := (Prod.snd : Plane → ℂ) ∘ change k j) _ hTj
    intro w hkw
    filter_upwards [continuous_fst.continuousAt.eventually (k.U.isOpen.eventually_mem hkw)] with q hq
    change tj q = c q * q.2
    by_cases h0 : q.2 = 0
    · have hq' : q = (q.1, 0) := Prod.ext rfl h0
      rw [hq', htj0 _ hq, mul_zero]
    · rw [← hco q h0, mul_comm]
  have hNum : Represents k k.mapsTo (c ^ m * u) (restrict (patchImage_mono hj') V) :=
    represents_congr (numerator_change hj' ⟨hu.1.mono fun _ hq ↦ ⟨hq.1.1, hq.2⟩,
      fun z hz ↦ hu.2 z (hi' hz)⟩ hv hc hco) hVj
  have hTeq := represents_unique rfl hRatio (hCsec.mul hTi)
  have hUeq := represents_unique rfl hNum ((hCsec.pow m).mul hUi)
  have hz'' : z ∈ lifts d k.image := k.mapsTo hz'
  refine ⟨evaluateSeries z (p.read Csec), ?_, ?_⟩
  · have he := congrArg (fun T : Formal g.S k.image ↦ evaluateSeries z (p.read T)) hTeq
    erw [eval_read_mul p hz'' Csec _, eval_read_restrict hp (patchImage_mono hj') j.fiberSection hz'',
      eval_read_restrict hp (patchImage_mono hi') i.fiberSection hz''] at he
    change evaluateSeries z (p.T j) = _ * evaluateSeries z (p.T i) at he
    rw [eval_T_eq_X_mul_R hp j hw, eval_T_eq_X_mul_R hp i hz, mul_left_comm] at he
    exact (mul_left_cancel₀ PowerSeries.X_ne_zero he).trans (mul_comm _ _)
  · let U' : Formal g.S k.image := restrict (patchImage_mono hi') U
    let V' : Formal g.S k.image := restrict (patchImage_mono hj') V
    calc
      evaluateSeries z (p.read V) = evaluateSeries z (p.read V') :=
        (eval_read_restrict hp (patchImage_mono hj') V hz'').symm
      _ = evaluateSeries z (p.read (Csec ^ m * U')) :=
        congrArg (fun G : Formal g.S k.image ↦ evaluateSeries z (p.read G)) hUeq
      _ = evaluateSeries z (p.read (Csec ^ m)) * evaluateSeries z (p.read U') :=
        eval_read_mul p hz'' (Csec ^ m) U'
      _ = _ := congrArg₂ (· * ·) (eval_read_pow p hz'' Csec m)
        (eval_read_restrict hp (patchImage_mono hi') U hz'')

theorem eval_R_constant_ne_zero (hp : IsHarmonic g Ω p) (i : g.Chart)
    {z : ℂ} (hz : z ∈ i.U) : constantCoeff (evaluateSeries z (p.R i)) ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_evaluateSeries, Candidate.coeff_R, (hp.chart i).1 z hz]
  exact conormal_ne_zero g i hz

theorem eval_R_ne_zero (hp : IsHarmonic g Ω p) (i : g.Chart)
    {z : ℂ} (hz : z ∈ i.U) : evaluateSeries z (p.R i) ≠ 0 := by
  intro h
  exact eval_R_constant_ne_zero hp i hz (by rw [h, map_zero])

private def harmonicLocal (p : Candidate g) (i : g.Chart) (U : Formal g.S i.image)
    (m : ℕ) (z : ℂ) : ℂ⟦X⟧ :=
  ((evaluateSeries z (p.R i)) ^ m)⁻¹ * evaluateSeries z (p.read U)

private theorem harmonicLocal_eq (hp : IsHarmonic g Ω p) (i : g.Chart) (U : Formal g.S i.image)
    (m : ℕ) {z : ℂ} (hz : z ∈ i.U) :
    (evaluateSeries z (p.R i)) ^ m * harmonicLocal p i U m z = evaluateSeries z (p.read U) := by
  unfold harmonicLocal
  rw [← mul_assoc, PowerSeries.mul_inv_cancel _ (by
    rw [map_pow]
    exact pow_ne_zero m (eval_R_constant_ne_zero hp i hz)), one_mul]

private theorem harmonicLocal_overlap (hp : IsHarmonic g Ω p) (i j : g.Chart)
    {m : ℕ} {f : g.S.M → ℂ} {u v : Plane → ℂ} (hu : Clears i m f u) (hv : Clears j m f v)
    {U : Formal g.S i.image} {V : Formal g.S j.image}
    (hU : Represents i i.mapsTo u U) (hV : Represents j j.mapsTo v V)
    {z : ℂ} (hz : z ∈ i.U) (hw : z ∈ j.U) :
    harmonicLocal p i U m z = harmonicLocal p j V m z := by
  obtain ⟨c, hc, h⟩ := harmonic_numerator_overlap hp i j hu hv hU hV hz hw
  apply mul_left_cancel₀ (pow_ne_zero m (eval_R_ne_zero hp j hw))
  rw [harmonicLocal_eq hp j V m hw, hc, mul_pow, mul_comm ((evaluateSeries z (p.R i)) ^ m),
    mul_assoc, harmonicLocal_eq hp i U m hz, h]

private theorem contDiffAt_coeff_mul {F G : Series} {z : ℂ} {n : WithTop ℕ∞}
    (hF : ∀ j, ContDiffAt ℝ n (coeff j F) z) (hG : ∀ j, ContDiffAt ℝ n (coeff j G) z)
    (m : ℕ) : ContDiffAt ℝ n (coeff m (F * G)) z := by
  rw [coeff_mul]
  have he : (∑ p ∈ Finset.antidiagonal m, coeff p.1 F * coeff p.2 G) =
      fun z ↦ ∑ p ∈ Finset.antidiagonal m, (coeff p.1 F * coeff p.2 G) z :=
    funext fun _ ↦ Finset.sum_apply ..
  rw [he]
  exact ContDiffAt.sum (f := fun q : ℕ × ℕ ↦ coeff q.1 F * coeff q.2 G)
    (fun q _ ↦ (hF q.1).mul (hG q.2))

private theorem contDiffAt_coeff_pow {F : Series} {z : ℂ} {n : WithTop ℕ∞}
    (hF : ∀ j, ContDiffAt ℝ n (coeff j F) z) (m : ℕ) :
    ∀ j, ContDiffAt ℝ n (coeff j (F ^ m)) z := by
  induction m with
  | zero =>
      intro j
      rw [pow_zero, coeff_one]
      split <;> exact contDiffAt_const
  | succ m ih => rw [pow_succ]; exact contDiffAt_coeff_mul ih hF

private theorem contDiffAt_coeff_inv_eval {F : Series} {z : ℂ} {r : WithTop ℕ∞}
    (hF : ∀ j, ContDiffAt ℝ r (coeff j F) z) (h0 : coeff 0 F z ≠ 0)
    (n : ℕ) : ContDiffAt ℝ r (fun w ↦ coeff n ((evaluateSeries w F)⁻¹)) z := by
  have hi : ContDiffAt ℝ r (fun w ↦ (coeff 0 F w)⁻¹) z := (hF 0).inv h0
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero =>
          have he : (fun w ↦ coeff 0 ((evaluateSeries w F)⁻¹)) =
              (fun w ↦ (coeff 0 F w)⁻¹) := by
            funext w
            rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv,
              ← coeff_zero_eq_constantCoeff_apply, coeff_evaluateSeries]
          rwa [he]
      | succ n =>
          have he (w : ℂ) : coeff (n + 1) ((evaluateSeries w F)⁻¹) =
              -(coeff 0 F w)⁻¹ * ∑ j ∈ Finset.antidiagonal (n + 1),
                if j.2 < n + 1 then coeff j.1 F w *
                  coeff j.2 (evaluateSeries w F)⁻¹ else 0 := by
            rw [PowerSeries.coeff_inv, ite_eq_right (Nat.succ_ne_zero _),
              ← coeff_zero_eq_constantCoeff_apply, coeff_evaluateSeries]
            congr 1
          rw [funext he]
          refine hi.neg.mul (ContDiffAt.sum fun j _ ↦ ?_)
          split
          · next hj => exact (hF j.1).mul (ih j.2 hj)
          · exact contDiffAt_const

private theorem harmonicLocal_regular (hp : IsHarmonic g Ω p) (i : g.Chart)
    (U : Formal g.S i.image) (m j : ℕ) {z : ℂ} (hz : z ∈ i.U) {r : WithTop ℕ∞}
    (hreg : ∀ (F : Formal g.S i.image) k, ContDiffAt ℝ r (coeff k (p.read F)) z) :
    ContDiffAt ℝ r (fun w ↦ coeff j (harmonicLocal p i U m w)) z := by
  have hR (k : ℕ) : ContDiffAt ℝ r (coeff k (p.R i)) z := by
    rw [Candidate.coeff_R]
    exact hreg i.fiberSection (k + 1)
  have h0 : coeff 0 (p.R i ^ m) z ≠ 0 := by
    rw [← coeff_evaluateSeries, coeff_zero_eq_constantCoeff_apply, map_pow, map_pow]
    exact pow_ne_zero m (eval_R_constant_ne_zero hp i hz)
  unfold harmonicLocal
  simp_rw [← map_pow, coeff_mul, coeff_evaluateSeries]
  exact ContDiffAt.sum fun q _ ↦
    (contDiffAt_coeff_inv_eval (contDiffAt_coeff_pow hR m) h0 q.1).mul
      (hreg U q.2)

/-- The local-gluing construction preserves the regularity of the harmonic chart
images. Taking r = ∞ uses just the smooth-section hypothesis. -/
theorem exists_harmonicExpansion_regular (hp : IsHarmonic g Ω p) {m : ℕ} (a : Am g.S m)
    (r : WithTop ℕ∞) (hreg : ∀ (i : g.Chart) (F : Formal g.S i.image) k z,
      z ∈ i.U → ContDiffAt ℝ r (coeff k (p.read F)) z) :
    ∃ F : Series, (∀ k, ContDiff ℝ r (coeff k F)) ∧ ∀ i : g.Chart,
      ∃ (W : Opens d.E) (hw : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)),
        (W : Set d.E) = d.proj '' (i.U : Set ℂ) ∧
        ∃ (u : Plane → ℂ) (T U : Formal g.S W),
          Numerator i a u ∧ Represents i hw Prod.snd T ∧ Represents i hw u U ∧
          let R : Series := PowerSeries.mk fun k ↦ coeff (k+1) (readLocal (p.φ W T))
          Series.sameOn i.U (R ^ m * F) (readLocal (p.φ W U)) := by
  classical
  obtain ⟨f, hf, he⟩ := a.property
  choose u hu using he
  have hu' (i : g.Chart) := (represents_existsUnique i (hu i).1).exists
  choose U hU using hu'
  let i₀ : ℂ → g.Chart := fun z ↦ (patch_cover g.S z).choose
  have h₀ (z : ℂ) : z ∈ (i₀ z).U := (patch_cover g.S z).choose_spec
  let F : Series := PowerSeries.mk fun j z ↦ coeff j (harmonicLocal p (i₀ z) (U (i₀ z)) m z)
  have hlocal (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) :
      evaluateSeries z F = harmonicLocal p i (U i) m z := by
    ext j
    rw [coeff_evaluateSeries, show coeff j F = _ from coeff_mk j _]
    exact congrArg (coeff j)
      (harmonicLocal_overlap hp (i₀ z) i (hu (i₀ z)) (hu i) (hU (i₀ z)) (hU i) (h₀ z) hz)
  refine ⟨F, ?_, ?_⟩
  · intro j
    rw [contDiff_iff_contDiffAt]
    intro z
    have hs := harmonicLocal_regular hp (i₀ z) (U (i₀ z)) m j (h₀ z)
      (fun G k ↦ hreg (i₀ z) G k z (h₀ z))
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [(i₀ z).U.isOpen.eventually_mem (h₀ z)] with w hw
    rw [← hlocal (i₀ z) hw, coeff_evaluateSeries]
  · intro i
    refine ⟨i.image, i.mapsTo, rfl, u i, i.fiberSection, U i, ⟨f, hf, hu i⟩, i.fiberRep, hU i, ?_⟩
    change Series.sameOn i.U (p.R i ^ m * F) (p.read (U i))
    intro z hz j
    rw [← coeff_evaluateSeries, map_mul, map_pow, hlocal i hz, harmonicLocal_eq hp i (U i) m hz,
      coeff_evaluateSeries]

theorem exists_harmonicExpansion_of_analytic (hp : IsHarmonic g Ω p) {m : ℕ} (a : Am g.S m)
    (hreg : ∀ (i : g.Chart) (F : Formal g.S i.image) k z,
      z ∈ i.U → ContDiffAt ℝ ⊤ (coeff k (p.read F)) z) :
    ∃! F : Series, HarmonicExpansion g p a F := by
  obtain ⟨F, hF⟩ := exists_harmonicExpansion_regular hp a ⊤ hreg
  exact ⟨F, hF, fun _ hG ↦ hG.unique hp hF⟩

end EllipticNeighborhoods
