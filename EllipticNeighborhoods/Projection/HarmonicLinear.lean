module

public import EllipticNeighborhoods.Projection.HarmonicAnalytic
public import EllipticNeighborhoods.Projection.Orthonormal
public import EllipticNeighborhoods.Projection.StandardLinear

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter TopologicalSpace TauCeti.holomorphicStructureSheaf
open scoped Topology Manifold ContDiff ComplexConjugate

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {p : Candidate g}
  {W : Opens d.E} {S : Surface d}

private theorem Represents.add {i : Patch S} {hw : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)}
    {u v : Plane → ℂ} {F G : Formal S W}
    (hF : Represents i hw u F) (hG : Represents i hw v G) :
    Represents i hw (u + v) (F + G) := by
  intro z hz
  obtain ⟨a, ha, eF⟩ := hF z hz
  obtain ⟨b, hb, eG⟩ := hG z hz
  refine ⟨a + b, ?_, ?_⟩
  · rw [map_add, ha, hb, ← Filter.Germ.coe_add]
    rfl
  · change F.val _ + G.val _ = _
    rw [eF, eG]
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_add, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, map_add]

private theorem Represents.smul {i : Patch S} {hw : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)}
    {u : Plane → ℂ} {F : Formal S W} (hF : Represents i hw u F) (c : ℂ) :
    Represents i hw (c • u) (c • F) := by
  have hc : Represents i hw (fun _ ↦ c) (algebraMap ℂ (Formal S W) c) := by
    intro z hz
    refine ⟨algebraMap ℂ _ c, toFilterGerm_algebraMap_stalk le_rfl c, ?_⟩
    apply AdicCompletion.ext_evalₐ
    intro n
    change (AdicCompletion.evalₐ (boundaryIdeal S (d.proj z)) n)
      (algebraMap ℂ (Tower S (d.proj z)) c) = _
    rw [AdicCompletion.evalₐ_of, IsScalarTower.algebraMap_apply ℂ (Stalk S (d.proj z))
      (Tower S (d.proj z)), AlgHom.commutes]
    rfl
  have he : c • u = (fun _ ↦ c) * u := rfl
  rw [he, Algebra.smul_def c F]
  exact hc.mul hF

private def Candidate.readEval (p : Candidate g) {W : Opens d.E} {z : ℂ}
    (hz : z ∈ lifts d W) : Formal g.S W →ₐ[ℂ] ℂ⟦X⟧ :=
  (PowerSeries.mapAlgHom (Pi.evalAlgHom ℂ (fun _ : lifts d W ↦ ℂ) ⟨z, hz⟩)).comp (p.φ W)

private theorem Candidate.readEval_eq (p : Candidate g) {W : Opens d.E} {z : ℂ}
    (hz : z ∈ lifts d W) (F : Formal g.S W) :
    p.readEval hz F = Series.evaluate z (p.read F) := by
  ext k
  rw [Series.coeff_evaluate, Candidate.read, coeff_readLocal_of_mem _ hz,
    Candidate.readEval, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, coeff_map]
  rfl

private theorem HarmonicExpansion.add {m : ℕ} {a b : Am g.S m} {F G : Series}
    (hF : HarmonicExpansion g p a F) (hG : HarmonicExpansion g p b G) :
    HarmonicExpansion g p (a + b) (F + G) := by
  refine ⟨fun k ↦ by rw [map_add]; exact (hF.1 k).add (hG.1 k), fun i ↦ ?_⟩
  obtain ⟨f, hf, hfu⟩ := a.property
  obtain ⟨u, hu⟩ := hfu i
  obtain ⟨q, hq, hqv⟩ := b.property
  obtain ⟨v, hv⟩ := hqv i
  have hnu : Numerator i a u := ⟨f, hf, hu⟩
  have hnv : Numerator i b v := ⟨q, hq, hv⟩
  obtain ⟨U, hU, -⟩ := represents_existsUnique i hu.1
  obtain ⟨V, hV, -⟩ := represents_existsUnique i hv.1
  refine ⟨i.image, i.mapsTo, rfl, u + v, i.fiberSection, U + V, hnu.add hnv,
    i.fiberRep, hU.add hV, fun z hz ↦ ?_⟩
  apply Series.evaluate_eq_iff.mp
  change Series.evaluate z (p.R i ^ m * (F + G)) = Series.evaluate z (p.read (U + V))
  rw [mul_add, map_add, Series.evaluate_eq_iff.mpr (hF.chart_eq i hnu hU z hz),
    Series.evaluate_eq_iff.mpr (hG.chart_eq i hnv hV z hz)]
  have hz' : z ∈ lifts d i.image := i.mapsTo hz
  simp only [← p.readEval_eq hz', map_add]

private theorem HarmonicExpansion.smul {m : ℕ} {a : Am g.S m} {F : Series}
    (hF : HarmonicExpansion g p a F) (c : ℂ) : HarmonicExpansion g p (c • a) (c • F) := by
  refine ⟨fun k ↦ by rw [coeff_smul]; exact (hF.1 k).const_smul c, fun i ↦ ?_⟩
  obtain ⟨f, hf, hfu⟩ := a.property
  obtain ⟨u, hu⟩ := hfu i
  have hnu : Numerator i a u := ⟨f, hf, hu⟩
  obtain ⟨U, hU, -⟩ := represents_existsUnique i hu.1
  refine ⟨i.image, i.mapsTo, rfl, c • u, i.fiberSection, c • U, hnu.smul c,
    i.fiberRep, hU.smul c, fun z hz ↦ ?_⟩
  apply Series.evaluate_eq_iff.mp
  change Series.evaluate z (p.R i ^ m * (c • F)) = Series.evaluate z (p.read (c • U))
  have hs : Series.evaluate z (c • (p.R i ^ m * F)) = c • Series.evaluate z (p.R i ^ m * F) := by
    ext k
    simp only [Series.coeff_evaluate, coeff_smul, Pi.smul_apply]
  rw [mul_smul_comm, hs, Series.evaluate_eq_iff.mpr (hF.chart_eq i hnu hU z hz)]
  have hz' : z ∈ lifts d i.image := i.mapsTo hz
  simp only [← p.readEval_eq hz', map_smul]

theorem HarmonicExpansion.raise (hp : IsHarmonic g Ω p)
    {m n : ℕ} {a : Am g.S m} {F : Series} (hF : HarmonicExpansion g p a F) (hmn : m ≤ n) :
    HarmonicExpansion g p (raisePole hmn a) ((X : Series) ^ (n - m) * F) := by
  refine ⟨fun k ↦ ?_, fun i ↦ ?_⟩
  · rw [coeff_X_pow_mul']
    split
    · exact hF.1 _
    · exact contDiff_const
  · obtain ⟨f, hf, hfu⟩ := a.property
    obtain ⟨u, hu⟩ := hfu i
    have hnu : Numerator i a u := ⟨f, hf, hu⟩
    obtain ⟨U, hU, -⟩ := represents_existsUnique i hu.1
    refine ⟨i.image, i.mapsTo, rfl, Prod.snd ^ (n - m) * u, i.fiberSection,
      i.fiberSection ^ (n - m) * U, hnu.raise hmn, i.fiberRep,
      (i.fiberRep.pow _).mul hU, fun z hz ↦ ?_⟩
    apply Series.evaluate_eq_iff.mp
    change Series.evaluate z (p.R i ^ n * (X ^ (n - m) * F)) =
      Series.evaluate z (p.read (i.fiberSection ^ (n - m) * U))
    have heT : Series.evaluate z (p.T i) = (X : ℂ⟦X⟧) * Series.evaluate z (p.R i) := by
      ext k
      cases k with
      | zero => simp [Series.coeff_evaluate, hp.T_zero i hz]
      | succ k => rw [coeff_succ_X_mul, Series.coeff_evaluate, Series.coeff_evaluate, Candidate.coeff_R]
    have hz' : z ∈ lifts d i.image := i.mapsTo hz
    rw [← p.readEval_eq hz', map_mul (p.readEval hz'), map_pow (p.readEval hz'),
      p.readEval_eq hz' i.fiberSection, p.readEval_eq hz' U,
      ← Series.evaluate_eq_iff.mpr (hF.chart_eq i hnu hU z hz)]
    change _ = Series.evaluate z (p.T i) ^ (n - m) * _
    rw [heT]
    simp only [map_mul, map_pow, show Series.evaluate z (X : Series) = X from map_X _, mul_pow]
    rw [mul_assoc, ← mul_assoc (Series.evaluate z (p.R i) ^ (n - m)), ← pow_add,
      Nat.sub_add_cancel hmn]
    ac_rfl

/-- The real-analytic harmonic expansion depends linearly on the pole germ. -/
def harmonicSeries (hp : IsHarmonic g Ω p) {h : Walls d} (ha : HasFormula (readGlobal p.A) h)
    (m : ℕ) : Am g.S m →ₗ[ℂ] Series where
  toFun a := (exists_harmonicExpansion hp ha a).exists.choose
  map_add' a b := by
    let exist := exists_harmonicExpansion hp ha (m := m)
    exact (exist (a + b)).exists.choose_spec.unique hp
      (((exist a).exists.choose_spec).add (exist b).exists.choose_spec)
  map_smul' c a := by
    let exist := exists_harmonicExpansion hp ha (m := m)
    exact (exist (c • a)).exists.choose_spec.unique hp ((exist a).exists.choose_spec.smul c)

theorem harmonicSeries_spec (hp : IsHarmonic g Ω p) {h : Walls d}
    (ha : HasFormula (readGlobal p.A) h) {m : ℕ} (a : Am g.S m) :
    HarmonicExpansion g p a (harmonicSeries hp ha m a) :=
  (exists_harmonicExpansion hp ha a).exists.choose_spec

theorem harmonicSeries_raise (hp : IsHarmonic g Ω p) {h : Walls d}
    (ha : HasFormula (readGlobal p.A) h) {m n : ℕ} (hmn : m ≤ n) (a : Am g.S m) :
    harmonicSeries hp ha n (raisePole hmn a) = X ^ (n - m) * harmonicSeries hp ha m a :=
  (harmonicSeries_spec hp ha (raisePole hmn a)).unique hp
    ((harmonicSeries_spec hp ha a).raise hp hmn)

theorem torusMean_add (d : Data) {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    torusMean d (f + g) = torusMean d f + torusMean d g := by
  have hi (s : ℝ) : (∫ r in (0 : ℝ)..1, (f + g) (r + s * d.τ)) =
      (∫ r in (0 : ℝ)..1, f (r + s * d.τ)) + ∫ r in (0 : ℝ)..1, g (r + s * d.τ) :=
    intervalIntegral.integral_add ((hf.comp (by fun_prop)).intervalIntegrable _ _)
      ((hg.comp (by fun_prop)).intervalIntegrable _ _)
  have hfc : Continuous (fun q : ℝ × ℝ ↦ f (q.2 + q.1 * d.τ)) := hf.comp (by fun_prop)
  have hgc : Continuous (fun q : ℝ × ℝ ↦ g (q.2 + q.1 * d.τ)) := hg.comp (by fun_prop)
  simp_rw [torusMean, hi]
  exact intervalIntegral.integral_add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfc 0 1
      |>.intervalIntegrable _ _)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc 0 1
      |>.intervalIntegrable _ _)

theorem torusMean_smul (d : Data) (c : ℂ) (f : ℂ → ℂ) :
    torusMean d (c • f) = c • torusMean d f := by
  simp only [torusMean, Pi.smul_apply, intervalIntegral.integral_smul]

theorem torusMean_sub (d : Data) {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    torusMean d (f - g) = torusMean d f - torusMean d g := by
  rw [sub_eq_add_neg, torusMean_add d hf hg.neg, ← neg_one_smul ℂ g, torusMean_smul, neg_one_smul]
  abel

theorem torusMean_sum (d : Data) {ι : Type*} (I : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ x ∈ I, Continuous (f x)) :
    torusMean d (∑ x ∈ I, f x) = ∑ x ∈ I, torusMean d (f x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [torusMean]
  | insert j J hj ih =>
      have hsum : Continuous (∑ i ∈ J, f i) := by
        change Continuous (fun z ↦ (∑ i ∈ J, f i) z)
        simp only [Finset.sum_apply]
        exact continuous_finsetSum _ fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        torusMean_add d (hf j (Finset.mem_insert_self _ _)) hsum]
      rw [ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

theorem continuous_frame (d : Data) (k : ℕ) : Continuous (frame d k) := by
  unfold frame Data.s
  fun_prop

theorem continuous_sigma (d : Data) (k : ℕ) (j : Fin (d.n * k)) :
    Continuous (sigma d k j).val := (TauCeti.mem_thetaSections_iff.mp (sigma d k j).property).1.continuous

theorem continuous_eta (d : Data) (k : ℕ) (j : Fin (d.n * k)) : Continuous (eta d k j) :=
  continuous_const.mul (Complex.continuous_conj.comp ((continuous_frame d k).mul (continuous_sigma d k j)))

/-- Every theta section is a finite linear combination of the normalized sigma functions. -/
theorem exists_sigma_expansion (d : Data) {k : ℕ} (hk : 0 < k)
    (σ : TauCeti.thetaSections (d.n * k) d.τ 0 0) :
    ∃ a : Fin (d.n * k) → ℂ, σ.val = fun z ↦ ∑ j, a j * (sigma d k j).val z := by
  let B := TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hk) d.hτ 0 0
  let C (j : Fin (d.n * k)) :=
    Complex.exp (kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * k))
  refine ⟨fun j ↦ B.repr σ j / C j, funext fun z ↦ ?_⟩
  have h := congrFun (congrArg Subtype.val (B.sum_repr σ).symm) z
  rw [Submodule.coe_sum, Finset.sum_apply] at h
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  change ((B.repr σ j • B j) : TauCeti.thetaSections _ _ _ _).val z =
    (B.repr σ j / C j) * ((C j • B j) : TauCeti.thetaSections _ _ _ _).val z
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  rw [div_mul_cancel₀ _ (show C j ≠ 0 from Complex.exp_ne_zero _)]

/-- Coefficient pairing with the dual theta element. -/
def thetaPairing (d : Data) (k : ℕ) (f : ℂ → ℂ) (j : Fin (d.n * k)) : ℂ :=
  torusMean d fun z ↦ frame d k z * f z * eta d k j z

theorem thetaPairing_add (d : Data) (k : ℕ) {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (j : Fin (d.n * k)) :
    thetaPairing d k (f + g) j = thetaPairing d k f j + thetaPairing d k g j := by
  unfold thetaPairing
  rw [show (fun z ↦ frame d k z * (f + g) z * eta d k j z) =
      (fun z ↦ frame d k z * f z * eta d k j z) + (fun z ↦ frame d k z * g z * eta d k j z)
      by funext z; simp [mul_add, add_mul]]
  exact torusMean_add d (((continuous_frame d k).mul hf).mul (continuous_eta d k j))
    (((continuous_frame d k).mul hg).mul (continuous_eta d k j))

theorem thetaPairing_smul (d : Data) (k : ℕ) (c : ℂ) (f : ℂ → ℂ) (j : Fin (d.n * k)) :
    thetaPairing d k (c • f) j = c • thetaPairing d k f j := by
  unfold thetaPairing
  rw [show (fun z ↦ frame d k z * (c • f) z * eta d k j z) =
    c • (fun z ↦ frame d k z * f z * eta d k j z) by funext z; simp [smul_eq_mul]; ring,
    torusMean_smul]

theorem thetaPairing_apply_expansion (d : Data) (k : ℕ) (a : Fin (d.n * k) → ℂ)
    (j : Fin (d.n * k)) :
    thetaPairing d k (fun z ↦ ∑ i, a i * (sigma d k i).val z) j = a j := by
  classical
  unfold thetaPairing
  rw [show (fun z ↦ frame d k z * (∑ i, a i * (sigma d k i).val z) * eta d k j z) =
      ∑ i, a i • (fun z ↦ frame d k z * (sigma d k i).val z * eta d k j z) by
      funext z
      simp only [Pi.smul_apply, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring]
  rw [torusMean_sum]
  · simp only [torusMean_smul, torusMean_sigma_eta, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro i _
    exact (((continuous_frame d k).mul (continuous_sigma d k i)).mul (continuous_eta d k j)).const_smul _

theorem orthogonal_of_thetaPairing (d : Data) {k : ℕ} (hk : 0 < k)
    {f : ℂ → ℂ} (hf : Continuous f) (q : Sections d)
    (hq : ∀ j, q.2 k j = thetaPairing d k f j) : Orthogonal d k f q := by
  intro σ
  let v : ℂ → ℂ := fun z ↦ ∑ j, q.2 k j * (sigma d k j).val z
  let r := f - v
  have hv : Continuous v :=
    continuous_finsetSum _ fun j _ ↦ (continuous_sigma d k j).const_mul _
  have hr : Continuous r := hf.sub hv
  have hzero (j : Fin (d.n * k)) : thetaPairing d k r j = 0 := by
    have he := thetaPairing_add d k hr hv j
    rw [sub_add_cancel] at he
    have hvj : thetaPairing d k v j = q.2 k j := thetaPairing_apply_expansion d k _ j
    rw [hvj, hq j, eq_comm, add_eq_right] at he
    exact he
  obtain ⟨a, ha⟩ := exists_sigma_expansion d hk σ
  change (torusMean d fun z ↦ frame d k z * r z * conj (frame d k z * σ.val z)) = 0
  have he : (fun z ↦ frame d k z * r z * conj (frame d k z * σ.val z)) =
      ∑ j, (conj (a j) / (Real.sqrt (2 * d.n * k * d.τ.im) : ℂ)) •
        (fun z ↦ frame d k z * r z * eta d k j z) := by
    funext z
    have hwidth : 0 < 2 * (d.n : ℝ) * k * d.τ.im :=
      mul_pos (mul_pos (mul_pos (by norm_num) (by exact_mod_cast d.hn)) (by exact_mod_cast hk)) d.hτ
    have hn : (Real.sqrt (2 * d.n * k * d.τ.im) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hwidth)
    simp only [ha, Finset.mul_sum, map_sum, Pi.smul_apply, Finset.sum_apply, eta, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, map_mul, map_mul]
    field_simp [hn]
  rw [he, torusMean_sum]
  · simp only [torusMean_smul]
    change (∑ j, (conj (a j) / (Real.sqrt (2 * d.n * k * d.τ.im) : ℂ)) •
      thetaPairing d k r j) = 0
    simp [hzero]
  · intro j _
    exact (((continuous_frame d k).mul hr).mul (continuous_eta d k j)).const_smul _

def harmonicValue (hp : IsHarmonic g Ω p) {h : Walls d} (ha : HasFormula (readGlobal p.A) h)
    {m : ℕ} (a : Am g.S m) : Sections d :=
  let F := harmonicSeries hp ha m a
  ofHeight d m (torusMean d (coeff m F)) (fun k ↦ thetaPairing d k (coeff (m - k) F))

theorem harmonicValue_fst (hp : IsHarmonic g Ω p) {h : Walls d}
    (ha : HasFormula (readGlobal p.A) h) {m : ℕ} (a : Am g.S m) :
    (harmonicValue hp ha a).1 = torusMean d (coeff m (harmonicSeries hp ha m a)) := rfl

theorem harmonicValue_snd (hp : IsHarmonic g Ω p) {h : Walls d}
    (ha : HasFormula (readGlobal p.A) h) {m k : ℕ} (a : Am g.S m) (hk : k ≤ m)
    (j : Fin (d.n * k)) :
    (harmonicValue hp ha a).2 k j = thetaPairing d k (coeff (m - k) (harmonicSeries hp ha m a)) j :=
  congrFun (ofHeight_apply_le hk) j

/-- The harmonic projection pairs each coefficient against the dual theta basis. -/
def harmonicProjection (hp : IsHarmonic g Ω p) {h : Walls d}
    (ha : HasFormula (readGlobal p.A) h) : Projection g.S :=
  fun m ↦ {
    toFun := harmonicValue hp ha
    map_add' := fun a b ↦ by
      apply Prod.ext
      · simp only [harmonicValue_fst, Prod.fst_add, map_add]
        exact torusMean_add d ((harmonicSeries_spec hp ha a).1 _).continuous
          ((harmonicSeries_spec hp ha b).1 _).continuous
      · ext k j
        by_cases hk : k ≤ m
        · simp only [Prod.snd_add, DFinsupp.add_apply, Pi.add_apply, harmonicValue_snd _ _ _ hk,
            map_add]
          exact thetaPairing_add d k ((harmonicSeries_spec hp ha a).1 _).continuous
            ((harmonicSeries_spec hp ha b).1 _).continuous _
        · have hz := ofHeight_mem d m
          simp only [Prod.snd_add, harmonicValue, DFinsupp.add_apply,
            hz _ _ k (Nat.lt_of_not_ge hk), Pi.zero_apply, add_zero]
    map_smul' := fun c a ↦ by
      apply Prod.ext
      · change (harmonicValue hp ha (c • a)).1 = c • (harmonicValue hp ha a).1
        simp only [harmonicValue_fst, map_smul, coeff_smul, torusMean_smul]
      · ext k j
        change (harmonicValue hp ha (c • a)).2 k j = c • (harmonicValue hp ha a).2 k j
        by_cases hk : k ≤ m
        · simp only [harmonicValue_snd _ _ _ hk, map_smul, coeff_smul, thetaPairing_smul]
        · have hz := ofHeight_mem d m
          simp only [harmonicValue, hz _ _ k (Nat.lt_of_not_ge hk), Pi.zero_apply, smul_zero] }

theorem harmonicProjection_spec (hp : IsHarmonic g Ω p) {h : Walls d}
    (ha : HasFormula (readGlobal p.A) h) {m : ℕ} (a : Am g.S m) :
    HarmonicProjection g p a (harmonicProjection hp ha m a) := by
  refine ⟨ofHeight_mem d m _ _, exists_harmonicExpansion hp ha a, fun F hF ↦ ?_⟩
  rw [hF.unique hp (harmonicSeries_spec hp ha a)]
  exact ⟨harmonicValue_fst hp ha a, fun k hk hk' ↦
    ⟨orthogonal_of_thetaPairing d hk ((harmonicSeries_spec hp ha a).1 _).continuous
      _ (harmonicValue_snd hp ha a hk'), harmonicValue_snd hp ha a hk'⟩⟩

theorem harmonicProjection_raise (hp : IsHarmonic g Ω p) {h : Walls d}
    (ha : HasFormula (readGlobal p.A) h) {m n : ℕ} (hmn : m ≤ n) (a : Am g.S m) :
    harmonicProjection hp ha n (raisePole hmn a) = harmonicProjection hp ha m a := by
  have he (k : ℕ) (hk : k ≤ m) :
      coeff (n - k) (harmonicSeries hp ha n (raisePole hmn a)) =
        coeff (m - k) (harmonicSeries hp ha m a) := by
    rw [harmonicSeries_raise hp ha hmn, coeff_X_pow_mul',
      ite_eq_left (show n - m ≤ n - k by omega), show n - k - (n - m) = m - k by omega]
  apply Prod.ext
  · change (harmonicValue hp ha (raisePole hmn a)).1 = (harmonicValue hp ha a).1
    rw [harmonicValue_fst, harmonicValue_fst]
    rw [show coeff n (harmonicSeries hp ha n (raisePole hmn a)) =
      coeff m (harmonicSeries hp ha m a) by simpa only [Nat.sub_zero] using he 0 (Nat.zero_le m)]
  · ext k j
    change (harmonicValue hp ha (raisePole hmn a)).2 k j = (harmonicValue hp ha a).2 k j
    by_cases hk : k ≤ m
    · rw [harmonicValue_snd hp ha _ (hk.trans hmn), harmonicValue_snd hp ha _ hk, he k hk]
    · rw [show (harmonicValue hp ha a).2 k j = 0 from
        congrFun (ofHeight_mem d m _ _ k (Nat.lt_of_not_ge hk)) j]
      by_cases hk' : k ≤ n
      · rw [harmonicValue_snd hp ha _ hk', harmonicSeries_raise hp ha hmn, coeff_X_pow_mul',
          ite_eq_right (show ¬ n - m ≤ n - k by omega)]
        simp [thetaPairing, torusMean]
      · exact congrFun (ofHeight_mem d n _ _ k (Nat.lt_of_not_ge hk')) j

theorem harmonicProjection_coherent (hp : IsHarmonic g Ω p) {h : Walls d}
    (ha : HasFormula (readGlobal p.A) h) : Coherent (harmonicProjection hp ha) := by
  intro m n a b hab
  rcases le_total m n with hmn | hnm
  · have hb : raisePole hmn a = b := Subtype.ext hab
    rw [← hb, harmonicProjection_raise hp ha hmn]
  · have ha' : raisePole hnm b = a := Subtype.ext hab.symm
    rw [← ha', harmonicProjection_raise hp ha hnm]

end EllipticNeighborhoods
