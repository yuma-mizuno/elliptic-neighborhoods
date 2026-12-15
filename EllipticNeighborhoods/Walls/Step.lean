module

public import EllipticNeighborhoods.Walls.NormalForm
public import EllipticNeighborhoods.Formal.Composition

/-! Algebra structure and coordinate images of the entire standard-step operator. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter TopologicalSpace Series
open scoped Topology ContDiff Manifold
variable {d : Data}

private theorem flow_iterate_entire (H F : entireSeries) (k : ℕ) :
    ((hamiltonianDerivation H)^[k] F).val = (bracket H.val)^[k] F.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hamiltonianDerivation_apply, ih]

private theorem flow_on_add (H F G : entireSeries) :
    flow H.val (F.val + G.val) = flow H.val F.val + flow H.val G.val := by
  let D := (hamiltonianDerivation H).toLinearMap
  have hadd (k : ℕ) : (bracket H.val)^[k] (F.val + G.val) =
      (bracket H.val)^[k] F.val + (bracket H.val)^[k] G.val := by
    change (bracket H.val)^[k] (F + G).val = _
    rw [← flow_iterate_entire, ← flow_iterate_entire, ← flow_iterate_entire]
    change (D^[k] (F + G)).val = (D^[k] F).val + (D^[k] G).val
    simp only [← pow_apply_eq_iterate]
    rw [map_add, Subalgebra.coe_add]
  ext m z
  simp only [flow, coeff_mk, map_add, Pi.add_apply, hadd, add_div, Finset.sum_add_distrib]

private theorem flow_on_scalar (H : entireSeries) (c : ℂ) :
    flow H.val ((algebraMap ℂ entireSeries c).val) = (algebraMap ℂ entireSeries c).val := by
  let F := algebraMap ℂ entireSeries c
  have hz (k : ℕ) (hk : k ≠ 0) : (bracket H.val)^[k] F.val = 0 := by
    rw [← flow_iterate_entire]
    cases k with
    | zero => contradiction
    | succ k =>
        rw [Function.iterate_succ_apply, Derivation.map_algebraMap,
          Function.iterate_fixed ((hamiltonianDerivation H).map_zero)]
        rfl
  ext m z
  change coeff m (flow H.val F.val) z = _
  rw [flow, coeff_mk, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · simp [F]
  · intro j _ hj
    rw [hz j hj, map_zero]
    simp

def wallAlgHom (h : Walls d) (s : ℚ) : entireSeries →ₐ[ℂ] entireSeries where
  toFun F := ⟨wallFlow h s F.val, by
    rw [wallFlow_eq_flow]
    exact entire_flow (entire_wall h s) F.property (wall_positive h s)⟩
  map_zero' := by
    apply Subtype.ext
    change wallFlow h s 0 = 0
    rw [wallFlow_eq_flow]
    simpa using flow_on_scalar ⟨wall h s, entire_wall h s⟩ 0
  map_one' := by
    apply Subtype.ext
    change wallFlow h s 1 = 1
    rw [wallFlow_eq_flow]
    simpa using flow_on_scalar ⟨wall h s, entire_wall h s⟩ 1
  map_add' F G := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, wallFlow_eq_flow]
    exact flow_on_add ⟨wall h s, entire_wall h s⟩ F G
  map_mul' F G := by
    apply Subtype.ext
    exact wallFlow_mul h s F.property G.property
  commutes' c := by
    apply Subtype.ext
    change wallFlow h s ((algebraMap ℂ entireSeries c).val) =
      (algebraMap ℂ entireSeries c).val
    rw [wallFlow_eq_flow]
    exact flow_on_scalar ⟨wall h s, entire_wall h s⟩ c

def deckStepAlgHom (d : Data) : entireSeries →ₐ[ℂ] entireSeries where
  toFun F := ⟨deckPull d (0, 1) F.val, entire_deckStep d F.property⟩
  map_zero' := Subtype.ext (deckPull_zero d _)
  map_one' := Subtype.ext (by
    change deckPull d (0, 1) 1 = 1
    have h : (C (fun _ : ℂ ↦ (1 : ℂ)) : Series) = 1 := map_one C
    exact h ▸ deckPull_C_const d (0, 1) 1)
  map_add' F G := Subtype.ext (deckPull_add d _ _ _)
  map_mul' F G := Subtype.ext (deck_mul d _ _ _)
  commutes' c := Subtype.ext (by
    change deckPull d (0, 1) (algebraMap ℂ Series c) = algebraMap ℂ Series c
    rw [PowerSeries.algebraMap_apply]
    exact deckPull_C_const d (0, 1) c)

/-- The finite ordered standard step acts by a complex-algebra endomorphism
on series with entire coefficients. -/
def standardStepAlgHom (h : Walls d) : List ℚ → entireSeries →ₐ[ℂ] entireSeries
  | [] => deckStepAlgHom d
  | s :: ss => (wallAlgHom h s).comp (standardStepAlgHom h ss)

theorem standardStepAlgHom_apply (h : Walls d) (ss : List ℚ) (F : entireSeries) :
    (standardStepAlgHom h ss F).val = standardStep h ss F.val := by
  induction ss with
  | nil =>
      apply PowerSeries.ext
      intro m
      funext z
      simp [standardStepAlgHom, deckStepAlgHom, standardStep, deckPull, Data.shift]
  | cons s ss ih =>
      change wallFlow h s (standardStepAlgHom h ss F).val = wallFlow h s (standardStep h ss F.val)
      rw [ih]

theorem entire_standardStep (h : Walls d) (ss : List ℚ) {F : Series} (hF : Entire F) :
    Entire (standardStep h ss F) := by
  let F' : entireSeries := ⟨F, hF⟩
  rw [← standardStepAlgHom_apply h ss F']
  exact (standardStepAlgHom h ss F').property

theorem coeff_zero_standardStep (h : Walls d) (ss : List ℚ) (F : Series) (z : ℂ) :
    coeff 0 (standardStep h ss F) z = coeff 0 F (z + d.τ) := by
  induction ss with
  | nil => simp [standardStep]
  | cons s ss ih =>
      change coeff 0 (wallFlow h s (standardStep h ss F)) z = _
      rw [wallFlow, coeff_mk]
      simpa using ih

theorem entire_base : Entire base := by
  intro j z
  rw [Series.base, coeff_C]
  split
  · exact analyticAt_id
  · exact analyticAt_const

theorem entire_X : Entire (X : Series) := by
  intro j z
  rw [coeff_X]
  split <;> exact analyticAt_const

private def entireCoefficient (a : ℂ → ℂ) (ha : ∀ z, AnalyticAt ℂ a z) : entireSeries :=
  ⟨C a, fun j z ↦ by
    rw [coeff_C]
    split
    · exact ha z
    · exact analyticAt_const⟩

def entireBase : entireSeries := ⟨base, entire_base⟩
def entireNormal : entireSeries := ⟨X, entire_X⟩

private theorem entire_dividedDifference {a : ℂ → ℂ} (ha : ∀ z, AnalyticAt ℂ a z) (z : ℂ) :
    ∃ b : ℂ → ℂ, (∀ w, AnalyticAt ℂ b w) ∧ ∀ w, a w = a z + (w - z) * b w := by
  have ha' : AnalyticAt ℂ (fun w : ℂ ↦ a (z + w)) 0 :=
    (ha z).comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero z)
  obtain ⟨b, hb, he⟩ := ha'.exists_eq_sum_add_pow_mul 1
  let r : ℂ → ℂ := fun w ↦ b (w - z)
  have hr (w : ℂ) : a w = a z + (w - z) * r w := by
    simpa [r, add_sub_cancel, add_comm z, smul_eq_mul] using he (w - z)
  refine ⟨r, fun w ↦ ?_, hr⟩
  by_cases hwz : w = z
  · subst w
    exact hb.comp_of_eq (analyticAt_id.fun_sub analyticAt_const) (sub_self z)
  · have hh : AnalyticAt ℂ (fun t ↦ (a t - a z) / (t - z)) w :=
      ((ha w).fun_sub analyticAt_const).div (analyticAt_id.fun_sub analyticAt_const)
        (sub_ne_zero.mpr hwz)
    refine hh.congr ?_
    filter_upwards [eventually_ne_nhds hwz] with t ht
    rw [hr t, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr ht)]

private theorem entire_split_scalar (a : ℂ → ℂ) (ha : ∀ z, AnalyticAt ℂ a z) (z : ℂ) :
    ∃ (b : ℂ → ℂ) (hb : ∀ w, AnalyticAt ℂ b w),
      entireCoefficient a ha = algebraMap ℂ entireSeries (a z) +
        (entireBase - algebraMap ℂ entireSeries z) * entireCoefficient b hb := by
  obtain ⟨b, hb, he⟩ := entire_dividedDifference ha z
  refine ⟨b, hb, Subtype.ext ?_⟩
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap,
    PowerSeries.algebraMap_apply]
  change C a = C (fun _ ↦ a z) + (C id - C (fun _ ↦ z)) * C b
  rw [← map_sub, ← map_mul, ← map_add]
  exact congrArg C (funext he)

private theorem entire_split (F : entireSeries) :
    ∃ G : entireSeries, F = entireCoefficient (coeff 0 F.val) (F.property 0) +
      entireNormal * G := by
  let G : entireSeries := ⟨PowerSeries.mk fun j ↦ coeff (j + 1) F.val, by
    intro j z
    rw [coeff_mk]
    exact F.property _ z⟩
  refine ⟨G, Subtype.ext ?_⟩
  change F.val = C (coeff 0 F.val) + X * G.val
  rw [add_comm, coeff_zero_eq_constantCoeff]
  exact eq_X_mul_shift_add_const F.val

private theorem eqBelow_mul_shift {a f g : ℂ⟦X⟧} {m : ℕ}
    (ha : coeff 0 a = 0) (h : EqBelow m f g) : EqBelow (m + 1) (a * f) (a * g) := by
  have ha' : EqBelow 1 a 0 := (eqBelow_one_iff _ _).mpr (by simpa using ha)
  have h' : EqBelow m (f - g) 0 := by
    intro j hj
    rw [map_sub, map_zero, h j hj, sub_self]
  intro j hj
  have hh := order_mul ha' h' j (by omega)
  rwa [mul_sub, map_sub, map_zero, sub_eq_zero] at hh

private theorem entire_hom_ext (f g : entireSeries →+* ℂ⟦X⟧) (c : ℂ)
    (hs : ∀ a : ℂ, f (algebraMap ℂ entireSeries a) = g (algebraMap ℂ entireSeries a))
    (hb : f entireBase = g entireBase) (ht : f entireNormal = g entireNormal)
    (hb0 : coeff 0 (f (entireBase - algebraMap ℂ entireSeries c)) = 0)
    (ht0 : coeff 0 (f entireNormal) = 0) : f = g := by
  have hb' : f (entireBase - algebraMap ℂ entireSeries c) =
      g (entireBase - algebraMap ℂ entireSeries c) := by rw [map_sub, map_sub, hb, hs]
  have hbase (m : ℕ) : ∀ a ha, EqBelow m (f (entireCoefficient a ha)) (g (entireCoefficient a ha)) := by
    induction m with
    | zero => intro a ha; exact eqBelow_zero _ _
    | succ m ih =>
        intro a ha
        obtain ⟨b, hb, he⟩ := entire_split_scalar a ha c
        rw [he, map_add, map_add, map_mul, map_mul, ← hb', ← hs]
        exact (EqBelow.refl _).add (eqBelow_mul_shift hb0 (ih b hb))
  have hall (m : ℕ) : ∀ F, EqBelow m (f F) (g F) := by
    induction m with
    | zero => intro F; exact eqBelow_zero _ _
    | succ m ih =>
        intro F
        obtain ⟨G, he⟩ := entire_split F
        conv_lhs => rw [he, map_add, map_mul]
        conv_rhs => rw [he, map_add, map_mul, ← ht]
        exact (hbase (m + 1) _ _).add (eqBelow_mul_shift ht0 (ih G))
  ext F m
  exact hall (m + 1) F m (Nat.lt_succ_self m)

private def evalBase (z : ℂ) : Series →+* ℂ⟦X⟧ :=
  PowerSeries.map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z)

private theorem coeff_evalBase (z : ℂ) (F : Series) (m : ℕ) :
    coeff m (evalBase z F) = coeff m F z := by rw [evalBase, coeff_map]; rfl

private def entirePullMap (Z V : Series) (z : ℂ) (hV : coeff 0 V z = 0) :
    entireSeries →+* ℂ⟦X⟧ where
  toFun F := evalBase z (Series.pull Z V F.val)
  map_zero' := by
    change evalBase z (Series.pull Z V 0) = 0
    have h : (C (fun _ : ℂ ↦ (0 : ℂ)) : Series) = 0 := map_zero C
    simpa only [h, map_zero] using congrArg (evalBase z) (Series.pull_scalar Z V 0)
  map_one' := by
    change evalBase z (Series.pull Z V 1) = 1
    have h : (C (fun _ : ℂ ↦ (1 : ℂ)) : Series) = 1 := map_one C
    simpa only [h, map_one] using congrArg (evalBase z) (Series.pull_scalar Z V 1)
  map_add' F G := by
    rw [Subalgebra.coe_add, ← map_add]
    apply PowerSeries.ext
    intro m
    rw [coeff_evalBase]
    exact Series.pull_add_at (fun j ↦ F.property j _) (fun j ↦ G.property j _) m
  map_mul' F G := by
    rw [Subalgebra.coe_mul, ← map_mul]
    apply PowerSeries.ext
    intro m
    rw [coeff_evalBase]
    exact Series.pull_mul_at hV (fun j ↦ F.property j _) (fun j ↦ G.property j _) m

theorem seriesAlgHom_substitution (D : entireSeries →ₐ[ℂ] Series)
    (hD : coeff 0 (D entireNormal) = 0) (F : entireSeries) :
    (D F) = Series.pull (D entireBase) (D entireNormal) F.val := by
  ext m z
  let Q := (D entireNormal)
  let P := (D entireBase)
  have hv : coeff 0 Q z = 0 := congrFun hD z
  let f := (evalBase z).comp D.toRingHom
  let g := entirePullMap P Q z hv
  have hf (G : entireSeries) : f G = evalBase z (D G) := rfl
  have hg (G : entireSeries) : g G = evalBase z (Series.pull P Q G.val) := rfl
  have hs (c : ℂ) : f (algebraMap ℂ entireSeries c) = evalBase z (C (fun _ ↦ c)) := by
    change evalBase z (D (algebraMap ℂ entireSeries c)) = _
    rw [AlgHom.commutes, PowerSeries.algebraMap_apply]
    rfl
  have hb : f entireBase = g entireBase := by
    rw [hf, hg]
    change evalBase z P = evalBase z (Series.pull P Q base)
    rw [Series.pull_base_eq]
  have ht : f entireNormal = g entireNormal := by
    rw [hf, hg]
    apply PowerSeries.ext
    intro j
    rw [coeff_evalBase, coeff_evalBase]
    exact (Series.pull_X_at hv j).symm
  have he := entire_hom_ext f g (coeff 0 P z) (fun c ↦ by
    rw [hs, hg, Subalgebra.coe_algebraMap, PowerSeries.algebraMap_apply]
    exact congrArg (evalBase z) (Series.pull_scalar P Q c).symm) hb ht
    (by
      rw [map_sub, hs, hf, map_sub, coeff_evalBase, coeff_evalBase, coeff_zero_C]
      exact sub_self _)
    (by rw [hf, coeff_evalBase]; exact hv)
  have hh := DFunLike.congr_fun he F
  rw [hf, hg] at hh
  simpa only [coeff_evalBase] using congrArg (coeff m) hh

theorem entireAlgHom_substitution (D : entireSeries →ₐ[ℂ] entireSeries)
    (hD : coeff 0 (D entireNormal).val = 0) (F : entireSeries) :
    (D F).val = Series.pull (D entireBase).val (D entireNormal).val F.val := by
  exact seriesAlgHom_substitution (entireSeries.val.comp D) hD F

theorem standardStep_substitution (h : Walls d) (ss : List ℚ) {F : Series} (hF : Entire F) :
    standardStep h ss F = Series.pull (standardStep h ss base) (standardStep h ss X) F := by
  have hX : coeff 0 (standardStepAlgHom h ss entireNormal).val = 0 := by
    rw [standardStepAlgHom_apply]
    funext z
    simp [entireNormal, coeff_zero_standardStep]
  simpa only [standardStepAlgHom_apply, entireBase, entireNormal] using
    entireAlgHom_substitution (standardStepAlgHom h ss) hX ⟨F, hF⟩

private def iteratedStepAlgHom (h : Walls d) (ss : List ℚ) :
    ℕ → entireSeries →ₐ[ℂ] entireSeries
  | 0 => AlgHom.id ℂ _
  | m + 1 => (standardStepAlgHom h ss).comp (iteratedStepAlgHom h ss m)

private theorem iteratedStepAlgHom_apply (h : Walls d) (ss : List ℚ) (m : ℕ) (F : entireSeries) :
    (iteratedStepAlgHom h ss m F).val = ((standardStep h ss)^[m]) F.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change (standardStepAlgHom h ss (iteratedStepAlgHom h ss m F)).val = _
      rw [standardStepAlgHom_apply, ih, Function.iterate_succ_apply']

theorem entire_standardIterate (h : Walls d) (ss : List ℚ) (m : ℕ) {F : Series} (hF : Entire F) :
    Entire ((standardStep h ss)^[m] F) := by
  let F' : entireSeries := ⟨F, hF⟩
  rw [← iteratedStepAlgHom_apply h ss m F']
  exact (iteratedStepAlgHom h ss m F').property

theorem coeff_zero_standardIterate (h : Walls d) (ss : List ℚ) (m : ℕ) (F : Series) (z : ℂ) :
    coeff 0 ((standardStep h ss)^[m] F) z = coeff 0 F (z + m * d.τ) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', coeff_zero_standardStep, ih]
      rw [show z + d.τ + (m : ℂ) * d.τ = z + ((m + 1 : ℕ) : ℂ) * d.τ by push_cast; ring]

theorem standardIterate_substitution (h : Walls d) (ss : List ℚ) (m : ℕ) {F : Series}
    (hF : Entire F) :
    (standardStep h ss)^[m] F =
      Series.pull ((standardStep h ss)^[m] base) ((standardStep h ss)^[m] X) F := by
  have hX : coeff 0 (iteratedStepAlgHom h ss m entireNormal).val = 0 := by
    rw [iteratedStepAlgHom_apply]
    funext z
    simp [entireNormal, coeff_zero_standardIterate]
  simpa only [iteratedStepAlgHom_apply, entireBase, entireNormal] using
    entireAlgHom_substitution (iteratedStepAlgHom h ss m) hX ⟨F, hF⟩

theorem deckPull_comp (d : Data) (k l : ℤ × ℤ) (F : Series) :
    deckPull d k (deckPull d l F) = deckPull d (k + l) F := by
  have hshift (z : ℂ) : d.shift l (d.shift k z) = d.shift (k + l) z := by
    simp only [Data.shift, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring
  have hfactor (z : ℂ) : d.factor (k + l) z = d.factor k z * d.factor l (d.shift k z) := by
    simp only [Data.factor, Prod.fst_add, Prod.snd_add, Data.shift]
    rw [add_comm k.1 l.1, add_comm k.2 l.2, TauCeti.thetaFactor_add]
    exact mul_comm _ _
  ext m z
  simp only [deckPull, coeff_mk, hshift, hfactor, mul_pow, mul_assoc]

theorem coeff_deckPull_int (d : Data) (a : ℤ) (F : Series) (m : ℕ) (z : ℂ) :
    coeff m (deckPull d (a, 0) F) z = coeff m F (z + a) := by
  simp [deckPull, Data.factor, Data.shift, TauCeti.thetaFactor_def]

private theorem deckPull_int_dz (d : Data) (a : ℤ) (F : Series) :
    deckPull d (a, 0) (dz F) = dz (deckPull d (a, 0) F) := by
  ext m z
  rw [coeff_deckPull_int, coeff_dz, coeff_dz, funext (coeff_deckPull_int d a F m),
    deriv_comp_add_const]

theorem deckPull_int_bracket (d : Data) (a : ℤ) (F G : Series) :
    deckPull d (a, 0) (bracket F G) = bracket (deckPull d (a, 0) F) (deckPull d (a, 0) G) := by
  simp only [bracket, deck_mul, deckPull_sub, deckPull_C_const, deckPull_euler, deckPull_int_dz]

theorem deckPull_int_wall (a : ℤ) (h : Walls d) (s : ℚ) :
    deckPull d (a, 0) (wall h s) = wall h s := by
  ext m z
  rw [coeff_deckPull_int]
  simp only [wall, coeff_mk]
  split
  · congr 1
    let p : ℤ := ⌊s * m⌋
    have he : Complex.exp (-(kappa * ((p * a : ℤ) : ℂ))) = 1 := by
      rw [← mul_neg, mul_comm, ← Int.cast_neg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [show -kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * (z + a)) =
        -kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * z) - kappa * ((p * a : ℤ) : ℂ) by
          push_cast; ring, sub_eq_add_neg, Complex.exp_add, he, mul_one]
  · rfl

theorem deckPull_int_wallFlow (a : ℤ) (h : Walls d) (s : ℚ) (F : Series) :
    deckPull d (a, 0) (wallFlow h s F) = wallFlow h s (deckPull d (a, 0) F) := by
  have hi (j : ℕ) : deckPull d (a, 0) ((bracket (wall h s))^[j] F) =
      (bracket (wall h s))^[j] (deckPull d (a, 0) F) := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', deckPull_int_bracket,
          deckPull_int_wall, ih]
  ext m z
  rw [coeff_deckPull_int]
  simp only [wallFlow, coeff_mk]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← hi, coeff_deckPull_int]

theorem deckPull_int_standardStep (a : ℤ) (h : Walls d) (ss : List ℚ) (F : Series) :
    deckPull d (a, 0) (standardStep h ss F) = standardStep h ss (deckPull d (a, 0) F) := by
  induction ss with
  | nil =>
      have he (G : Series) : standardStep h [] G = deckPull d (0, 1) G := by
        ext m z
        simp [standardStep, deckPull, Data.shift]
      rw [he, he, deckPull_comp, deckPull_comp, add_comm]
  | cons s ss ih =>
      change deckPull d (a, 0) (wallFlow h s (standardStep h ss F)) =
        wallFlow h s (standardStep h ss (deckPull d (a, 0) F))
      rw [deckPull_int_wallFlow, ih]

theorem deckPull_int_base (d : Data) (a : ℤ) :
    deckPull d (a, 0) base = base + C (fun _ ↦ (a : ℂ)) := by
  ext m z
  rw [coeff_deckPull_int]
  cases m <;> simp [base]

theorem standardStep_base_add (h : Walls d) (ss : List ℚ) (a : ℂ) :
    standardStep h ss (base + C (fun _ ↦ a)) = standardStep h ss base + C (fun _ ↦ a) := by
  let Z : entireSeries := ⟨base, entire_base⟩
  let A := algebraMap ℂ entireSeries a
  have hA : A.val = (C (fun _ ↦ a) : Series) := by
    dsimp only [A]
    rw [Subalgebra.coe_algebraMap, PowerSeries.algebraMap_apply]
    rfl
  have he : (standardStepAlgHom h ss (Z + A)).val =
      (standardStepAlgHom h ss Z).val + A.val := by
    rw [map_add, Subalgebra.coe_add]
    exact congrArg ((standardStepAlgHom h ss Z).val + ·)
      (congrArg Subtype.val ((standardStepAlgHom h ss).commutes a))
  rw [standardStepAlgHom_apply, standardStepAlgHom_apply, Subalgebra.coe_add, hA] at he
  exact he

theorem standardStep_base_translate (h : Walls d) (ss : List ℚ) (a : ℤ) :
    deckPull d (a, 0) (standardStep h ss base) =
      standardStep h ss base + C (fun _ ↦ (a : ℂ)) := by
  rw [deckPull_int_standardStep, deckPull_int_base, standardStep_base_add]

theorem standardStep_base_increment_periodic (h : Walls d) (ss : List ℚ) (a : ℤ) :
    deckPull d (a, 0) (standardStep h ss base - base) = standardStep h ss base - base := by
  rw [deckPull_sub, standardStep_base_translate, deckPull_int_base]
  abel

theorem standardStep_X_periodic (h : Walls d) (ss : List ℚ) (a : ℤ) :
    deckPull d (a, 0) (standardStep h ss X) = standardStep h ss X := by
  have he : deckPull d (a, 0) (X : Series) = X := by
    ext m z
    rw [coeff_deckPull_int, coeff_X]
    split <;> rfl
  rw [deckPull_int_standardStep, he]

end EllipticNeighborhoods
