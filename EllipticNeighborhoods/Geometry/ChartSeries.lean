module

public import EllipticNeighborhoods.Geometry.ChartJet

/-! Local analytic power-series coordinates on the completed structure sheaf. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter TopologicalSpace TauCeti TauCeti.holomorphicStructureSheaf PowerSeries
open scoped Topology Manifold ContDiff

variable {d : Data} {S : Surface d}

/-- A lift in a patch is unique over its projected open. -/
def Patch.liftEquiv (i : Patch S) : i.U ≃ i.image :=
  Equiv.ofBijective (fun z ↦ ⟨d.proj z, i.mapsTo z.property⟩)
    ⟨fun z w h ↦ Subtype.ext (i.injOn z.property w.property (congrArg Subtype.val h)), by
      rintro ⟨x, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩⟩

theorem Patch.liftEquiv_apply (i : Patch S) (z : i.U) :
    i.liftEquiv z = ⟨d.proj z, i.mapsTo z.property⟩ := rfl

/-- Extending by zero supplies an ambient representative for analytic functions
whose domain is an open subset. -/
def extendCoeff {U : Opens ℂ} (f : U → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : z ∈ U then f ⟨z, h⟩ else 0

@[simp] theorem extendCoeff_on {U : Opens ℂ} (f : U → ℂ) {z : ℂ} (hz : z ∈ U) :
    extendCoeff f z = f ⟨z, hz⟩ := by
  simp [extendCoeff, hz]

/-- Formal series whose coefficients are holomorphic functions on U. -/
def ChartSeries (U : Opens ℂ) :=
  {F : PowerSeries (U → ℂ) // ∀ j (z : U), AnalyticAt ℂ (extendCoeff (coeff j F)) z}

def Patch.readChartSeries (i : Patch S) (F : Formal S i.image) : ChartSeries i.U := by
  let G : PowerSeries (i.U → ℂ) := PowerSeries.mk fun j z ↦
    i.cutCoeff F (Nat.lt_succ_self j) z z.property
  refine ⟨G, fun j z ↦ ?_⟩
  obtain ⟨a, ha, he⟩ := i.cutCoeff_analytic F (Nat.lt_succ_self j) z.property
  refine ha.congr ?_
  filter_upwards [he] with w hw
  obtain ⟨hw, e⟩ := hw
  rw [extendCoeff_on _ hw, e.symm]
  simp only [G, coeff_mk]

theorem Patch.coeff_readChartSeries (i : Patch S) (F : Formal S i.image) (j : ℕ) (z : i.U) :
    coeff j (i.readChartSeries F).val z = i.cutCoeff F (Nat.lt_succ_self j) z z.property := by
  simp only [Patch.readChartSeries, coeff_mk]

theorem Patch.coeff_readChartSeries_at_cut (i : Patch S) (F : Formal S i.image)
    {j m : ℕ} (hj : j < m) (z : i.U) :
    coeff j (i.readChartSeries F).val z = i.cutCoeff F hj z z.property := by
  rw [i.coeff_readChartSeries]
  exact congrArg (eval 𝓘(ℂ) ℂ z) (i.cutCoeffGerm_factor F (Nat.lt_succ_self j) hj z z.property)

theorem Patch.readChartSeries_add (i : Patch S) (F G : Formal S i.image) :
    (i.readChartSeries (F + G)).val = (i.readChartSeries F).val + (i.readChartSeries G).val := by
  ext j z
  simp only [map_add, Pi.add_apply, i.coeff_readChartSeries, Patch.cutCoeff, Patch.cutCoeffGerm]
  change eval 𝓘(ℂ) ℂ z (truncatedCoeff _
    (chartStalkJetEquiv i z.property _
      (cut S (d.proj z) _ (F.val ⟨d.proj z, i.mapsTo z.property⟩ +
        G.val ⟨d.proj z, i.mapsTo z.property⟩)))) = _
  simp only [map_add]

theorem Patch.readChartSeries_mul (i : Patch S) (F G : Formal S i.image) :
    (i.readChartSeries (F * G)).val = (i.readChartSeries F).val * (i.readChartSeries G).val := by
  ext j z
  rw [i.coeff_readChartSeries, PowerSeries.coeff_mul]
  simp only [Finset.sum_apply, Pi.mul_apply]
  let x : i.image := ⟨d.proj z, i.mapsTo z.property⟩
  let e := chartStalkJetEquiv i z.property (j + 1)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (e (cut S (d.proj z) (j + 1) (F.val x)))
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (e (cut S (d.proj z) (j + 1) (G.val x)))
  change eval 𝓘(ℂ) ℂ z (truncatedCoeff (Nat.lt_succ_self j)
    (e (cut S (d.proj z) (j + 1) (F.val x * G.val x)))) = _
  rw [map_mul, map_mul, ← hp, ← hq, ← map_mul, truncatedCoeff_mk, Polynomial.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro uv huv
  have hsum := Finset.mem_antidiagonal.mp huv
  have h₁ : uv.1 < j + 1 := by omega
  have h₂ : uv.2 < j + 1 := by omega
  rw [i.coeff_readChartSeries_at_cut F h₁, i.coeff_readChartSeries_at_cut G h₂, map_mul]
  change eval 𝓘(ℂ) ℂ z (p.coeff uv.1) * eval 𝓘(ℂ) ℂ z (q.coeff uv.2) =
    eval 𝓘(ℂ) ℂ z (truncatedCoeff h₁ (e (cut S (d.proj z) (j + 1) (F.val x)))) *
    eval 𝓘(ℂ) ℂ z (truncatedCoeff h₂ (e (cut S (d.proj z) (j + 1) (G.val x))))
  rw [← hp, ← hq, truncatedCoeff_mk, truncatedCoeff_mk]

theorem Patch.readChartSeries_algebraMap (i : Patch S) (c : ℂ) :
    (i.readChartSeries (algebraMap ℂ (Formal S i.image) c)).val =
      algebraMap ℂ (PowerSeries (i.U → ℂ)) c := by
  ext j z
  rw [i.coeff_readChartSeries]
  unfold Patch.cutCoeff Patch.cutCoeffGerm
  change eval 𝓘(ℂ) ℂ z (truncatedCoeff _
    (chartStalkJetEquiv i z.property _
      (cut S (d.proj z) _ (algebraMap ℂ (Tower S (d.proj z)) c)))) = _
  have hcut : cut S (d.proj z) (j + 1) (algebraMap ℂ (Tower S (d.proj z)) c) =
      Ideal.Quotient.mk _ (algebraMap ℂ (Stalk S (d.proj z)) c) := by
    change (AdicCompletion.evalₐ (boundaryIdeal S (d.proj z)) (j + 1))
      (algebraMap ℂ (Tower S (d.proj z)) c) = _
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
  rw [hcut, ← Patch.jetEval_C_algebraMap i z.property, chartStalkJetEquiv_mk,
    truncatedCoeff_mk]
  cases j <;> simp [Polynomial.coeff_C, PowerSeries.algebraMap_apply]
  exact eval_eq_of_toFilterGerm_eq (toFilterGerm_algebraMap_stalk le_rfl c)

def Patch.readChartAlgHom (i : Patch S) :
    Formal S i.image →ₐ[ℂ] PowerSeries (i.U → ℂ) where
  toFun F := (i.readChartSeries F).val
  map_zero' := by simpa using i.readChartSeries_algebraMap 0
  map_one' := by simpa using i.readChartSeries_algebraMap 1
  map_add' := i.readChartSeries_add
  map_mul' := i.readChartSeries_mul
  commutes' := i.readChartSeries_algebraMap

theorem Patch.readChartSeries_injective (i : Patch S) : Function.Injective i.readChartSeries := by
  intro F G he
  apply formal_ext_cut
  intro x m
  apply i.cut_eq_of_coeff_eq m _ x
  intro j hj z hz
  have h := congrFun (congrArg (fun A : ChartSeries i.U ↦ coeff j A.val) he) ⟨z, hz⟩
  rw [i.coeff_readChartSeries, i.coeff_readChartSeries] at h
  have hF := i.cutCoeffGerm_factor F (Nat.lt_succ_self j) hj z hz
  have hG := i.cutCoeffGerm_factor G (Nat.lt_succ_self j) hj z hz
  unfold Patch.cutCoeff at h ⊢
  rwa [← hF, ← hG]

private def basePolynomial {U : Opens ℂ} (A : ChartSeries U) (m : ℕ) (z : U) :
    Polynomial (ModelStalk ℂ z) :=
  ∑ j ∈ (Finset.range m).attach, Polynomial.monomial j.val (modelGerm (A.property j.val z))

private theorem basePolynomial_coeff {U : Opens ℂ} (A : ChartSeries U) {j m : ℕ}
    (hj : j < m) (z : U) :
    truncatedCoeff hj (Ideal.Quotient.mk _ (basePolynomial A m z)) =
      modelGerm (A.property j z) :=
  truncatedCoeff_model_polynomial hj (fun k _ ↦ A.property k z)

private def chartFamily (i : Patch S) (A : ChartSeries i.U) (m : ℕ) :
    ∀ x : i.image, JetAt S x m :=
  Equiv.piCongrLeft (fun x : i.image ↦ JetAt S x m) i.liftEquiv fun z ↦
    (chartStalkJetEquiv i z.property m).symm (Ideal.Quotient.mk _ (basePolynomial A m z))

private theorem chartFamily_lift (i : Patch S) (A : ChartSeries i.U) (m : ℕ) (z : i.U) :
    chartFamily i A m (i.liftEquiv z) =
      (chartStalkJetEquiv i z.property m).symm (Ideal.Quotient.mk _ (basePolynomial A m z)) :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

private theorem chartFamily_compatible (i : Patch S) (A : ChartSeries i.U) {m n : ℕ}
    (hmn : m ≤ n) (x : i.image) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := boundaryIdeal S x) hmn)
        (chartFamily i A n x) = chartFamily i A m x := by
  obtain ⟨z, rfl⟩ := i.liftEquiv.surjective x
  rw [chartFamily_lift, chartFamily_lift]
  change Ideal.Quotient.factor
    (Ideal.pow_le_pow_right (I := boundaryIdeal S (d.proj z)) hmn) _ = _
  apply (chartStalkJetEquiv i z.property m).injective
  rw [chartStalkJetEquiv_factor _ _ hmn, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  apply truncated_ext
  intro j hj
  rw [truncatedCoeff_factor hj hmn, basePolynomial_coeff, basePolynomial_coeff]

private theorem chartFamily_section (i : Patch S) (A : ChartSeries i.U) (m : ℕ) :
    QuotientSection S i.image m (chartFamily i A m) := by
  let a := fun j ↦ extendCoeff (coeff j A.val)
  let p : Plane → ℂ := fun q ↦ ∑ j ∈ Finset.range m, a j q.1 * q.2 ^ j
  let f : S.M → ℂ := p ∘ i.e
  have hp : AnalyticOnNhd ℂ p (axis i.U) := by
    rintro ⟨w, t⟩ ⟨hw, ht⟩
    change t = 0 at ht
    subst t
    have hfst : AnalyticAt ℂ (Prod.fst : Plane → ℂ) (w, 0) := analyticAt_fst
    have hsum : AnalyticAt ℂ (∑ j ∈ Finset.range m, fun q : Plane ↦ a j q.1 * q.2 ^ j) (w, 0) :=
      Finset.analyticAt_sum (Finset.range m) fun j _ ↦
        ((A.property j ⟨w, hw⟩).comp_of_eq hfst rfl).mul (analyticAt_snd.pow j)
    convert hsum using 1
    funext q
    exact (Finset.sum_apply q (Finset.range m) (fun j q ↦ a j q.1 * q.2 ^ j)).symm
  have ex (z : i.U) := i.stalk_exists hp z.property
  have hregular (z : i.U) : ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ) ω f (S.ι (d.proj z)) :=
    ((exists_toFilterGerm_nhds_eq_iff.mp (ex z)).self_of_nhds)
  let V : Opens S.M := ⟨{y | ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ) ω f y},
    isOpen_setOfPred_contMDiffAt (by simp)⟩
  let fV := ofContMDiff (I := 𝓘(ℂ, Plane)) (fun y : V ↦ f y)
    (fun y ↦ contMDiffAt_subtype_iff.mpr y.property)
  intro x
  obtain ⟨z, rfl⟩ := i.liftEquiv.surjective x
  refine ⟨V, hregular z, fV, fun x hx ↦ ?_⟩
  obtain ⟨w, rfl⟩ := i.liftEquiv.surjective x
  rw [chartFamily_lift]
  apply (chartStalkJetEquiv i w.property m).injective
  rw [RingEquiv.apply_symm_apply]
  symm
  apply chartStalkJetEquiv_of_polynomial i w.property
    (f := f) (a := a) (b := 0)
  · exact fun j _ ↦ A.property j w
  · exact analyticAt_const
  · filter_upwards [i.e.open_target.mem_nhds (i.axis_mem_target w.property)] with q hq
    change p (i.e (i.e.symm q)) = p q + q.2 ^ m * 0
    rw [i.e.right_inv hq, mul_zero, add_zero]
  · exact toFilterGerm_germ le_rfl hx fV f fun y ↦ ofContMDiff_apply _ _ y

theorem Patch.readChartSeries_surjective (i : Patch S) : Function.Surjective i.readChartSeries := by
  intro A
  obtain ⟨F, hF, -⟩ := ((completionLimit S) i.image).2.2 (chartFamily i A)
    (chartFamily_section i A) (fun _ _ h x ↦ chartFamily_compatible i A h x)
  refine ⟨F, Subtype.ext ?_⟩
  ext j z
  rw [i.coeff_readChartSeries]
  unfold Patch.cutCoeff Patch.cutCoeffGerm
  have h := hF (j + 1) (i.liftEquiv z)
  rw [chartFamily_lift] at h
  change cut S (d.proj z) (j + 1) (F.val ⟨d.proj z, i.mapsTo z.property⟩) = _ at h
  rw [h, RingEquiv.apply_symm_apply,
    basePolynomial_coeff, eval_modelGerm, extendCoeff_on]

/-- On a chart the analytic completed structure sheaf is represented by power
series whose coefficients are holomorphic functions in the base variable. -/
def completedChartEquiv (i : Patch S) : Formal S i.image ≃ ChartSeries i.U :=
  Equiv.ofBijective i.readChartSeries ⟨i.readChartSeries_injective, i.readChartSeries_surjective⟩

theorem Patch.cut_completedChartEquiv_symm (i : Patch S) (A : ChartSeries i.U) (m : ℕ) (z : i.U) :
    cut S (d.proj z) m (((completedChartEquiv i).symm A).val (i.liftEquiv z)) =
      (chartStalkJetEquiv i z.property m).symm (Ideal.Quotient.mk _ (∑ j ∈ (Finset.range m).attach,
        Polynomial.monomial j.val (modelGerm (A.property j.val z)))) := by
  obtain ⟨F, hF, -⟩ := ((completionLimit S) i.image).2.2 (chartFamily i A)
    (chartFamily_section i A) (fun _ _ h x ↦ chartFamily_compatible i A h x)
  have hr : completedChartEquiv i F = A := by
    apply Subtype.ext
    ext j w
    change coeff j (i.readChartSeries F).val w = _
    rw [i.coeff_readChartSeries]
    unfold Patch.cutCoeff Patch.cutCoeffGerm
    have h := hF (j + 1) (i.liftEquiv w)
    rw [chartFamily_lift] at h
    change cut S (d.proj w) (j + 1) (F.val ⟨d.proj w, i.mapsTo w.property⟩) = _ at h
    rw [h, RingEquiv.apply_symm_apply, basePolynomial_coeff, eval_modelGerm, extendCoeff_on]
  have hEq : (completedChartEquiv i).symm A = F :=
    ((completedChartEquiv i).symm_apply_eq).mpr hr.symm
  rw [hEq]
  change cut S (i.liftEquiv z) m (F.val (i.liftEquiv z)) = _
  simpa only [basePolynomial] using (hF m (i.liftEquiv z)).trans (chartFamily_lift i A m z)

theorem Patch.mem_readChartAlgHom_range (i : Patch S) (A : PowerSeries (i.U → ℂ)) :
    A ∈ i.readChartAlgHom.range ↔ ∀ j (z : i.U), AnalyticAt ℂ (extendCoeff (coeff j A)) z := by
  constructor
  · rintro ⟨F, rfl⟩
    exact (i.readChartSeries F).property
  · intro h
    obtain ⟨F, hF⟩ := i.readChartSeries_surjective ⟨A, h⟩
    exact ⟨F, congrArg Subtype.val hF⟩

/-- The chart comparison preserves the complex-algebra operations on sections. -/
def completedChartAlgEquiv (i : Patch S) : Formal S i.image ≃ₐ[ℂ] i.readChartAlgHom.range :=
  AlgEquiv.ofInjective i.readChartAlgHom fun _ _ h ↦
    i.readChartSeries_injective (Subtype.ext h)

theorem Patch.cut_eq_iff_readChartSeries (i : Patch S) {F G : Formal S i.image} (m : ℕ) :
    (∀ x : i.image, cut S x m (F.val x) = cut S x m (G.val x)) ↔
      ∀ j < m, coeff j (i.readChartSeries F).val = coeff j (i.readChartSeries G).val := by
  constructor
  · intro h j hj
    funext z
    rw [i.coeff_readChartSeries_at_cut F hj, i.coeff_readChartSeries_at_cut G hj]
    unfold Patch.cutCoeff Patch.cutCoeffGerm
    rw [h ⟨d.proj z, i.mapsTo z.property⟩]
  · intro h x
    refine i.cut_eq_of_coeff_eq m (fun j hj z hz ↦ ?_) x
    have he := congrFun (h j hj) (⟨z, hz⟩ : i.U)
    rwa [i.coeff_readChartSeries_at_cut F hj, i.coeff_readChartSeries_at_cut G hj] at he

end EllipticNeighborhoods
