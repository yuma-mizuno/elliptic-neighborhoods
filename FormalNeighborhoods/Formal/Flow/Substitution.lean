module

public import FormalNeighborhoods.Formal.Chart.Standard

/-!
# Formal substitution by wall flows

A wall flow acts by substitution by the images of the base and normal coordinates. The logarithmic Jacobian of the resulting chart is one.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter WallConstantTerm
open scoped Topology

private theorem entire_scalar_series {f : ℂ → ℂ} (eF : Differentiable ℂ f) : Entire (C f) := by
  intro j z
  rw [coeff_C]
  split_ifs
  · exact eF.analyticAt z
  · exact analyticAt_const

private def entireRing : Subring Series where
  carrier := {U | Entire U}
  zero_mem' := by intro j z; rw [map_zero]; exact analyticAt_const
  one_mem' := by
    rw [← map_one (C : (ℂ → ℂ) →+* Series)]
    exact entire_scalar_series (differentiable_const _)
  add_mem' {F G} hF hG := fun j z ↦ by rw [map_add]; exact (hF j z).add (hG j z)
  neg_mem' hF := hF.neg
  mul_mem' hF hG := hF.mul hG

private def cSeries (f : ℂ → ℂ) (eF : Differentiable ℂ f) : entireRing := ⟨C f, entire_scalar_series eF⟩

private def cValue (z : ℂ) : entireRing := cSeries (fun _ ↦ z) (differentiable_const _)

private def hCoordinate : entireRing := cSeries id differentiable_id

private def vCoordinate : entireRing := ⟨X, Entire.X⟩

private def transferTail (F : entireRing) : entireRing :=
  ⟨Series.tail F.val, fun j z ↦ by rw [Series.tail, coeff_mk]; exact F.property (j+1) z⟩

private theorem entire_divided_difference {f : ℂ → ℂ} (eF : Differentiable ℂ f) (z : ℂ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ f = fun w ↦ f z + (w-z) * g w := by
  obtain ⟨g, eg, he⟩ := Series.analytic_divided_difference (eF.analyticAt z)
  refine ⟨g, fun w ↦ ?_, he⟩
  by_cases hw : w = z
  · subst w
    exact eg.differentiableAt
  · have hh : AnalyticAt ℂ (fun t ↦ (f t - f z) / (t-z)) w :=
      ((eF.analyticAt w).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw)
    apply (hh.congr ?_).differentiableAt
    filter_upwards [isOpen_ne.mem_nhds hw] with t ht
    have h := congrFun he t
    change (f t - f z) / (t - z) = g t
    exact ((eq_div_iff (sub_ne_zero.mpr ht)).mpr (by linear_combination -h)).symm

private theorem cSeries_split {f : ℂ → ℂ} (eF : Differentiable ℂ f) (z : ℂ) :
    ∃ (g : ℂ → ℂ) (eG : Differentiable ℂ g), cSeries f eF =
      cValue (f z) + (hCoordinate - cValue z) * cSeries g eG := by
  obtain ⟨g, eG, he⟩ := entire_divided_difference eF z
  refine ⟨g, eG, Subtype.ext ?_⟩
  change C f = C (fun _ ↦ f z) + (C id - C (fun _ ↦ z)) * C g
  rw [← map_sub, ← map_mul, ← map_add]
  exact congrArg C he

private theorem entireSeries_split (F : entireRing) :
    F = cSeries (coeff 0 F.val) (fun z ↦ (F.property 0 z).differentiableAt) + vCoordinate * transferTail F := by
  apply Subtype.ext
  apply PowerSeries.ext
  intro j
  change coeff j F.val = coeff j (C (coeff 0 F.val) + X * Series.tail F.val)
  cases j with
  | zero => simp
  | succ j => simp [coeff_succ_X_mul, Series.tail]

private theorem entire_hom_ext {z : ℂ} (f g : entireRing →+* ℂ⟦X⟧)
    (hval : ∀ a, f (cValue a) = g (cValue a)) (hz : f hCoordinate = g hCoordinate)
    (hz₀ : coeff 0 (f (hCoordinate - cValue z)) = 0)
    (hv : f vCoordinate = g vCoordinate) (hv₀ : coeff 0 (f vCoordinate) = 0) : f = g := by
  have hbase : f (hCoordinate - cValue z) = g (hCoordinate - cValue z) := by
    rw [map_sub, map_sub, hz, hval]
  have hc (m : ℕ) : ∀ a ha, AgreeBelow m (f (cSeries a ha)) (g (cSeries a ha)) := by
    induction m with
    | zero => intro a ha; exact agreeBelow_zero _ _
    | succ m ih =>
      intro a ha
      obtain ⟨b, hb, he⟩ := cSeries_split ha z
      rw [he, map_add, map_add, map_mul, map_mul, ← hbase, ← hval]
      exact (AgreeBelow.refl _ _).add (Series.eqBelow_mul_succ hz₀ (ih b hb))
  have hall (m : ℕ) (F : entireRing) : AgreeBelow m (f F) (g F) := by
    induction m generalizing F with
    | zero => exact agreeBelow_zero _ _
    | succ m ih =>
      conv_lhs => rw [entireSeries_split F]
      conv_rhs => rw [entireSeries_split F]
      rw [map_add, map_add, map_mul, map_mul, ← hv]
      exact (hc (m+1) _ _).add (Series.eqBelow_mul_succ hv₀ (ih (transferTail F)))
  ext F m
  exact hall (m+1) F m (Nat.lt_succ_self m)

private def evalPoleFlow (H : Series) (eH : Entire H) (hH : coeff 0 H = 0) (z : ℂ) :
    entireRing →+* ℂ⟦X⟧ where
  toFun F := evaluateSeries z (poleFlow 0 H F.val)
  map_zero' := by
    change evaluateSeries z (poleFlow 0 H 0) = 0
    have he := poleFlow_scalar H 0
    change poleFlow 0 H (C (0 : ℂ → ℂ)) = C 0 at he
    rw [map_zero] at he
    rw [he, map_zero]
  map_one' := by
    change evaluateSeries z (poleFlow 0 H 1) = 1
    have he := poleFlow_scalar H 1
    change poleFlow 0 H (C (1 : ℂ → ℂ)) = C 1 at he
    rw [map_one] at he
    rw [he, map_one]
  map_add' F G := by
    have he := poleFlow_sub eH (entireRing.add_mem F.property G.property) G.property 0
    change poleFlow 0 H (F.val + G.val - G.val) = poleFlow 0 H (F.val + G.val) - poleFlow 0 H G.val at he
    rw [add_sub_cancel_right, eq_sub_iff_add_eq] at he
    change evaluateSeries z (poleFlow 0 H (F.val + G.val)) = _
    rw [← he, map_add]
  map_mul' F G := by
    change evaluateSeries z (poleFlow 0 H (F.val * G.val)) = _
    rw [poleFlow_mul 0 0 eH F.property G.property hH, map_mul]

private def evalEntirePull (Z V : Series) (z : ℂ) (hV : coeff 0 V z = 0) : entireRing →+* ℂ⟦X⟧ :=
  (Series.pullHom Z V z hV).comp
    { toFun := fun F ↦ ⟨F.val, fun j ↦ F.property j (coeff 0 Z z)⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- The chart whose base and transverse coordinates are the images under a single Hamiltonian wall
flow. -/
def flowChart (H : Series) : ChartMap :=
  ⟨poleFlow 0 H Series.base, Series.tail (poleFlow 0 H X)⟩

theorem flowChart_transverse (H : Series) : X * (flowChart H).R = poleFlow 0 H X :=
  x_mul_tail_of_zero (by change coeff 0 (flow poleDerivative 0 H X) = 0; rw [coeff_flow_zero, coeff_zero_X])

/-- The action of a Hamiltonian flow on entire series is substitution by its base and transverse
coordinates. -/
theorem flowChart_substitution {H : Series} (eH : Entire H) (hH : coeff 0 H = 0)
    {U : Series} (eU : Entire U) : (flowChart H).act U = poleFlow 0 H U := by
  let Z := poleFlow 0 H Series.base
  let V := poleFlow 0 H X
  have h₀ : coeff 0 V = 0 := by
    change coeff 0 (flow poleDerivative 0 H X) = 0
    rw [coeff_flow_zero, coeff_zero_X]
  have hz₀ : coeff 0 Z = id := by
    change coeff 0 (flow poleDerivative 0 H Series.base) = id
    rw [coeff_flow_zero, Series.base, coeff_zero_C]
  ext j z
  rw [ChartMap.act, flowChart_transverse]
  let f := evalPoleFlow H eH hH z
  let g := evalEntirePull Z V z (congrFun h₀ z)
  have hEq : f = g := by
    apply entire_hom_ext (z := z)
    · intro a
      change evaluateSeries z (poleFlow 0 H (C (fun _ ↦ a))) = evaluateSeries z (Series.pull Z V (C fun _ ↦ a))
      rw [poleFlow_scalar, Series.pull_scalar]
    · change evaluateSeries z Z = evaluateSeries z (Series.pull Z V Series.base)
      rw [Series.pull_base_eq]
    · rw [map_sub]
      change coeff 0 (evaluateSeries z Z - evaluateSeries z (poleFlow 0 H (C fun _ ↦ z))) = 0
      rw [poleFlow_scalar, map_sub, coeff_evaluateSeries, coeff_evaluateSeries, hz₀, coeff_zero_C]
      exact sub_self _
    · change evaluateSeries z V = evaluateSeries z (Series.pull Z V X)
      exact Series.evaluate_eq_iff.mpr fun m ↦ (Series.pull_X_at (Z := Z) (congrFun h₀ z) m).symm
    · change coeff 0 (evaluateSeries z V) = 0
      rw [coeff_evaluateSeries, h₀, Pi.zero_apply]
  have h := congrArg (fun T : entireRing →+* ℂ⟦X⟧ ↦ coeff j (T ⟨U, eU⟩)) hEq
  change coeff j (evaluateSeries z (poleFlow 0 H U)) = coeff j (evaluateSeries z (Series.pull Z V U)) at h
  rw [coeff_evaluateSeries, coeff_evaluateSeries] at h
  exact h.symm

private def evalStandardStep {d : Data} (h : Walls d) (ss : List ℚ) (z : ℂ) : entireRing →+* ℂ⟦X⟧ where
  toFun F := evaluateSeries z (standardStep h ss F.val)
  map_zero' := by
    have he := poleStandardStep_scalar h ss 0
    change standardStep h ss (C (0 : ℂ → ℂ)) = C 0 at he
    rw [map_zero] at he
    change evaluateSeries z (standardStep h ss 0) = 0
    rw [he, map_zero]
  map_one' := by
    have he := poleStandardStep_scalar h ss 1
    change standardStep h ss (C (1 : ℂ → ℂ)) = C 1 at he
    rw [map_one] at he
    change evaluateSeries z (standardStep h ss 1) = 1
    rw [he, map_one]
  map_add' F G := by
    have he := poleStandardStep_sub h ss 0 (entireRing.add_mem F.property G.property) G.property
    change standardStep h ss (F.val + G.val - G.val) = standardStep h ss (F.val + G.val) -
      standardStep h ss G.val at he
    rw [add_sub_cancel_right, eq_sub_iff_add_eq] at he
    change evaluateSeries z (standardStep h ss (F.val + G.val)) = _
    rw [← he, map_add]
  map_mul' F G := by
    change evaluateSeries z (standardStep h ss (F.val * G.val)) = _
    rw [standardStep, poleStandardStep_mul h ss 0 0 F.property G.property, map_mul]

theorem finiteStandardChart_substitution {d : Data} (h : Walls d) (ss : List ℚ)
    {U : Series} (eU : Entire U) : (finiteStandardChart h ss).act U = standardStep h ss U := by
  let Z := standardStep h ss Series.base
  let V := standardStep h ss X
  have h₀ : coeff 0 V = 0 := standardStep_X_zero h ss
  have hz₀ : coeff 0 Z = fun z ↦ z + d.τ := standardStep_base_zero h ss
  ext j z
  rw [ChartMap.act, finiteStandardChart_transverse]
  let f := evalStandardStep h ss z
  let g := evalEntirePull Z V z (congrFun h₀ z)
  have hEq : f = g := by
    apply entire_hom_ext (z := z + d.τ)
    · intro a
      change evaluateSeries z (standardStep h ss (C (fun _ ↦ a))) = evaluateSeries z (Series.pull Z V (C fun _ ↦ a))
      rw [standardStep, poleStandardStep_scalar, Series.pull_scalar]
    · change evaluateSeries z Z = evaluateSeries z (Series.pull Z V Series.base)
      rw [Series.pull_base_eq]
    · rw [map_sub]
      change coeff 0 (evaluateSeries z Z - evaluateSeries z (standardStep h ss (C fun _ ↦ z + d.τ))) = 0
      rw [standardStep, poleStandardStep_scalar, map_sub, coeff_evaluateSeries, coeff_evaluateSeries, hz₀, coeff_zero_C]
      exact sub_self _
    · change evaluateSeries z V = evaluateSeries z (Series.pull Z V X)
      exact Series.evaluate_eq_iff.mpr fun m ↦ (Series.pull_X_at (Z := Z) (congrFun h₀ z) m).symm
    · change coeff 0 (evaluateSeries z V) = 0
      rw [coeff_evaluateSeries, h₀, Pi.zero_apply]
  have he := congrArg (fun T : entireRing →+* ℂ⟦X⟧ ↦ coeff j (T ⟨U, eU⟩)) hEq
  change coeff j (evaluateSeries z (standardStep h ss U)) = coeff j (evaluateSeries z (Series.pull Z V U)) at he
  rw [coeff_evaluateSeries, coeff_evaluateSeries] at he
  exact he.symm

/-- The full standard chart acts through a finite depth by the ordered standard action on an
entire series. -/
theorem standardChart_act_agree {d : Data} (h : Walls d) {μ : ℝ} {M : ℕ} {ss : List ℚ}
    (hs : IsSlopeList d μ M ss) {U : Series} (eU : Entire U) :
    AgreeBelow (M+1) ((standardChart h μ).act U) (standardStep h ss U) := by
  obtain ⟨hZ,hR⟩ := standardChart_agree h hs
  rw [← finiteStandardChart_substitution h ss eU]
  exact Series.pull_agree_coordinates hZ ((AgreeBelow.x_mul_series hR).mono (by omega)) U

theorem flowChart_logJac {H : Series} (eH : Entire H) (hH : coeff 0 H = 0) :
    (flowChart H).logJac = (flowChart H).R := by
  let c : Series := C (fun _ ↦ kappa⁻¹)
  have hk : kappa ≠ 0 := by
    unfold kappa
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hc : IsUnit c :=
    (show IsUnit (fun _ : ℂ ↦ kappa⁻¹) from
      isUnit_iff_exists_inv.mpr ⟨fun _ ↦ kappa, funext fun _ ↦ inv_mul_cancel₀ hk⟩).map C
  have hPB := poleFlow_poisson eH Entire.X (entire_scalar_series differentiable_id) hH
  rw [show poisson X (C id) = c * X from poisson_X_base, poisson_jacobian] at hPB
  rw [poleFlow_mul 0 0 eH (entire_scalar_series (differentiable_const _)) Entire.X hH,
    show poleFlow 0 H c = c from poleFlow_scalar H kappa⁻¹] at hPB
  have he : X * (flowChart H).R = X * (flowChart H).logJac := by
    rw [flowChart_transverse, (flowChart H).logJac_eq_jacobian, flowChart_transverse]
    exact hc.mul_right_inj.mp hPB
  apply PowerSeries.ext
  intro j
  have h := congrArg (coeff (j+1)) he.symm
  simpa only [coeff_succ_X_mul] using h

end FormalNeighborhoods
