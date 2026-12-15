module

public import EllipticNeighborhoods.Formal.Taylor

import Mathlib.Analysis.Analytic.Order

/-! Local composition of Taylor pullbacks. -/
public section
noncomputable section

namespace EllipticNeighborhoods.Series

open PowerSeries Filter
open scoped Topology

@[expose] def coeffsAnalytic (x : ℂ) : Subring Series where
  carrier := {F | ∀ k, AnalyticAt ℂ (coeff k F) x}
  zero_mem' := by intro k; rw [map_zero]; exact analyticAt_const
  one_mem' := by intro k; rw [coeff_one]; split_ifs <;> exact analyticAt_const
  add_mem' {F G} hF hG := by
    intro k
    rw [map_add]
    exact (hF k).add (hG k)
  neg_mem' {F} hF := by
    intro k
    rw [map_neg]
    exact (hF k).neg
  mul_mem' {F G} hF hG := by
    intro k
    rw [coeff_mul]
    exact Finset.analyticAt_sum _ fun p _ ↦ (hF p.1).mul (hG p.2)

@[expose] def constant {c : ℂ} (f : ℂ → ℂ) (hf : AnalyticAt ℂ f c) : coeffsAnalytic c :=
  ⟨C f, fun j ↦ by rw [coeff_C]; split_ifs; exacts [hf, analyticAt_const]⟩

@[expose] def coordinate {c : ℂ} : coeffsAnalytic c := constant id analyticAt_id

@[expose] def transverse {c : ℂ} : coeffsAnalytic c :=
  ⟨X, fun j ↦ by
    rw [show (X : Series) = X ^ 1 by rw [pow_one], coeff_X_pow]
    split_ifs <;> exact analyticAt_const⟩

@[expose] def evaluate (z : ℂ) : Series →+* ℂ⟦X⟧ :=
  PowerSeries.map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z)

theorem coeff_evaluate (z : ℂ) (F : Series) (j : ℕ) :
    coeff j (evaluate z F) = coeff j F z := by
  rw [evaluate, coeff_map]
  rfl

@[expose] def pullAt (Z V : Series) (z : ℂ) : coeffsAnalytic (coeff 0 Z z) → ℂ⟦X⟧ :=
  fun F ↦ evaluate z (pull Z V F.val)

theorem pullAt_zero (Z V : Series) (z : ℂ) : pullAt Z V z 0 = 0 := by
  have h := pull_scalar Z V 0
  unfold pullAt
  have hC : (C (fun _ : ℂ ↦ (0 : ℂ)) : Series) = 0 := map_zero C
  simpa only [hC, Subring.coe_zero, map_zero] using congrArg (evaluate z) h

@[expose] def pullHom (Z V : Series) (z : ℂ) (hV : coeff 0 V z = 0) :
    coeffsAnalytic (coeff 0 Z z) →+* ℂ⟦X⟧ where
  toFun := pullAt Z V z
  map_zero' := pullAt_zero Z V z
  map_one' := by
    simp only [pullAt, Subring.coe_one]
    have hC : (C (fun _ : ℂ ↦ (1 : ℂ)) : Series) = 1 := map_one C
    simpa only [hC, map_one] using congrArg (evaluate z) (pull_scalar Z V 1)
  map_add' F G := by
    apply PowerSeries.ext
    intro j
    simp only [pullAt, Subring.coe_add, ← map_add, coeff_evaluate]
    exact pull_add_at F.property G.property j
  map_mul' F G := by
    apply PowerSeries.ext
    intro j
    simp only [pullAt, Subring.coe_mul, ← map_mul, coeff_evaluate]
    exact pull_mul_at hV F.property G.property j

@[expose] def pullToAnalytic (Z V : Series) (x : ℂ)
    (hZ : ∀ j, AnalyticAt ℂ (coeff j Z) x) (hV : ∀ j, AnalyticAt ℂ (coeff j V) x)
    (F : coeffsAnalytic (coeff 0 Z x)) : coeffsAnalytic x :=
  ⟨pull Z V F.val, analytic_coeff_pull hZ hV F.property⟩

theorem eventually_coeff_pull_add {Z V : Series} {x : ℂ}
    (hZ : AnalyticAt ℂ (coeff 0 Z) x) (F G : coeffsAnalytic (coeff 0 Z x)) (m : ℕ) :
    coeff m (pull Z V (F.val + G.val)) =ᶠ[𝓝 x]
      coeff m (pull Z V F.val + pull Z V G.val) := by
  have h (j : ℕ) : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ (coeff j F.val) (coeff 0 Z y) ∧
      AnalyticAt ℂ (coeff j G.val) (coeff 0 Z y) :=
    hZ.continuousAt.eventually ((F.property j).eventually_analyticAt.and
      (G.property j).eventually_analyticAt)
  have ht := ((Finset.eventually_all (Finset.range (m + 1))).2 fun j _ ↦ h j)
  filter_upwards [ht] with y hy
  simp only [pull, coeff_mk, map_add, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_add (hy j hj).1.contDiffAt (hy j hj).2.contDiffAt, add_div, add_mul]

theorem eventually_coeff_pull_mul {Z V : Series} {x : ℂ}
    (hZ : AnalyticAt ℂ (coeff 0 Z) x) (hV : coeff 0 V =ᶠ[𝓝 x] 0)
    (F G : coeffsAnalytic (coeff 0 Z x)) (m : ℕ) :
    coeff m (pull Z V (F.val * G.val)) =ᶠ[𝓝 x]
      coeff m (pull Z V F.val * pull Z V G.val) := by
  have h (j : ℕ) : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ (coeff j F.val) (coeff 0 Z y) ∧
      AnalyticAt ℂ (coeff j G.val) (coeff 0 Z y) :=
    hZ.continuousAt.eventually ((F.property j).eventually_analyticAt.and
      (G.property j).eventually_analyticAt)
  let F' := PowerSeries.mk fun j ↦ if j ≤ m then coeff j F.val else 0
  let G' := PowerSeries.mk fun j ↦ if j ≤ m then coeff j G.val else 0
  have hf : EqBelow (m + 1) F' F.val := by
    intro j hj
    simp [F', Nat.lt_succ_iff.mp hj]
  have hg : EqBelow (m + 1) G' G.val := by
    intro j hj
    simp [G', Nat.lt_succ_iff.mp hj]
  have ht := ((Finset.eventually_all (Finset.range (m + 1))).2 fun j _ ↦ h j)
  filter_upwards [ht, hV] with y hy hVy
  have eqmul := pull_mul_at (Z := Z) (V := V) (z := y) (F := F') (G := G') hVy
    (fun j ↦ by
      by_cases hj : j ≤ m
      · simpa [F', hj] using (hy j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))).1
      · simp only [F', coeff_mk, ite_eq_right hj]; exact analyticAt_const)
    (fun j ↦ by
      by_cases hj : j ≤ m
      · simpa [G', hj] using (hy j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))).2
      · simp only [G', coeff_mk, ite_eq_right hj]; exact analyticAt_const)
  have ha : EqBelow (m + 1) (pull Z V F') (pull Z V F.val) :=
    fun j hj ↦ funext fun s ↦ coeff_pull_congr (Z := Z) (V := V) (z := s)
      (fun i hi ↦ by rw [hf i (hi.trans_lt hj)])
  have hb : EqBelow (m + 1) (pull Z V G') (pull Z V G.val) :=
    fun j hj ↦ funext fun s ↦ coeff_pull_congr (Z := Z) (V := V) (z := s)
      (fun i hi ↦ by rw [hg i (hi.trans_lt hj)])
  rw [← coeff_pull_congr (Z := Z) (V := V) (z := y)
    (fun j hj ↦ by rw [hf.mul hg j (Nat.lt_succ_iff.mpr hj)])]
  exact (eqmul m).trans (congrFun (ha.mul hb m (Nat.lt_succ_self m)) y)

private def pullHomAtCenter (Z V : Series) (z c : ℂ) (hV : coeff 0 V z = 0)
    (hc : coeff 0 Z z = c) : coeffsAnalytic c →+* ℂ⟦X⟧ :=
  hc ▸ pullHom Z V z hV

private theorem coeff_pullHomAtCenter {Z V : Series} {z c : ℂ}
    (hV : coeff 0 V z = 0) (hc : coeff 0 Z z = c) (F : coeffsAnalytic c) (m : ℕ) :
    coeff m (pullHomAtCenter Z V z c hV hc F) = coeff m (pull Z V F.val) z := by
  subst c
  exact coeff_evaluate _ _ _

private def compoundPull (Z V Z' V' : Series) (z x : ℂ)
    (hx : coeff 0 Z' z = x)
    (hZ : ∀ j, AnalyticAt ℂ (coeff j Z) x) (hV : ∀ j, AnalyticAt ℂ (coeff j V) x)
    (hV₀ : coeff 0 V =ᶠ[𝓝 x] 0) (hV' : coeff 0 V' z = 0) :
    coeffsAnalytic (coeff 0 Z x) →+* ℂ⟦X⟧ where
  toFun F := pullHomAtCenter Z' V' z x hV' hx (pullToAnalytic Z V x hZ hV F)
  map_zero' := by
    rw [show pullToAnalytic Z V x hZ hV 0 = 0 by
      apply Subtype.ext
      have hC : (C (fun _ : ℂ ↦ (0 : ℂ)) : Series) = 0 := map_zero C
      simpa only [pullToAnalytic, Subring.coe_zero, hC] using pull_scalar Z V 0]
    exact map_zero _
  map_one' := by
    rw [show pullToAnalytic Z V x hZ hV 1 = 1 by
      apply Subtype.ext
      have hC : (C (fun _ : ℂ ↦ (1 : ℂ)) : Series) = 1 := map_one C
      simpa only [pullToAnalytic, Subring.coe_one, hC] using pull_scalar Z V 1]
    exact map_one _
  map_add' F G := by
    rw [← map_add]
    apply PowerSeries.ext
    intro m
    rw [coeff_pullHomAtCenter, coeff_pullHomAtCenter]
    exact coeff_pull_congr (fun j _ ↦ hx.symm ▸ eventually_coeff_pull_add (hZ 0) F G j)
  map_mul' F G := by
    rw [← map_mul]
    apply PowerSeries.ext
    intro m
    rw [coeff_pullHomAtCenter, coeff_pullHomAtCenter]
    exact coeff_pull_congr (fun j _ ↦ hx.symm ▸ eventually_coeff_pull_mul (hZ 0) hV₀ F G j)

theorem eqBelow_mul_succ {a b b' : ℂ⟦X⟧} {m : ℕ}
    (ha : coeff 0 a = 0) (hb : EqBelow m b b') :
    EqBelow (m + 1) (a * b) (a * b') := by
  have ha' := (eqBelow_one_iff a 0).mpr (by rwa [map_zero])
  have hb' : EqBelow m (b - b') 0 := by
    intro j hj
    rw [map_sub, map_zero, hb j hj, sub_self]
  intro j hj
  have h := order_mul ha' hb' j (by omega)
  rwa [mul_sub, map_sub, map_zero, sub_eq_zero] at h

private theorem analytic_divided_difference {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ f = fun y ↦ f c + (y - c) * g y := by
  have h : AnalyticAt ℂ (fun w : ℂ ↦ f (c + w)) 0 := by
    exact hf.comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero c)
  obtain ⟨G, hG, hGeq⟩ := h.exists_eq_sum_add_pow_mul 1
  refine ⟨fun y ↦ G (y - c), hG.comp_of_eq (analyticAt_id.fun_sub analyticAt_const) (sub_self c), ?_⟩
  funext y
  simpa [add_sub_cancel, add_comm c, smul_eq_mul] using hGeq (y - c)

theorem constant_split {c : ℂ} (f : ℂ → ℂ) (hf : AnalyticAt ℂ f c) :
    ∃ (g : ℂ → ℂ) (hg : AnalyticAt ℂ g c),
      constant f hf =
        constant (fun _ ↦ f c) analyticAt_const +
          (coordinate - constant (fun _ ↦ c) analyticAt_const) * constant g hg := by
  obtain ⟨g, hg, heq⟩ := analytic_divided_difference hf
  refine ⟨g, hg, ?_⟩
  apply Subtype.ext
  change C f = C (fun _ ↦ f c) + (C id - C (fun _ ↦ c)) * C g
  rw [← map_sub, ← map_mul, ← map_add]
  exact congrArg C heq

@[expose] def shift {c : ℂ} (F : coeffsAnalytic c) : coeffsAnalytic c :=
  ⟨PowerSeries.mk (fun j ↦ coeff (j + 1) F.val), fun j ↦ by simpa using F.property (j + 1)⟩

theorem series_split {c : ℂ} (F : coeffsAnalytic c) :
    F = constant (coeff 0 F.val) (F.property 0) + transverse * shift F := by
  apply Subtype.ext
  apply PowerSeries.ext
  intro j
  simp only [constant, transverse, shift, Subring.coe_add, Subring.coe_mul, map_add]
  cases j with
  | zero => simp
  | succ j =>
    have h := coeff_X_pow_mul (PowerSeries.mk (fun i ↦ coeff (i + 1) F.val)) 1 j
    rw [pow_one, coeff_mk] at h
    simp [h]

private theorem hom_ext {c : ℂ} (f g : coeffsAnalytic c →+* ℂ⟦X⟧)
    (hscalar : ∀ a : ℂ, f (constant (fun _ ↦ a) analyticAt_const) =
      g (constant (fun _ ↦ a) analyticAt_const))
    (hbase : f coordinate = g coordinate)
    (hbase₀ : coeff 0 (f (coordinate - constant (fun _ ↦ c) analyticAt_const)) = 0)
    (htrans : f transverse = g transverse) (htrans₀ : coeff 0 (f transverse) = 0) : f = g := by
  have hbase' : f (coordinate - constant (fun _ ↦ c) analyticAt_const) =
      g (coordinate - constant (fun _ ↦ c) analyticAt_const) := by
    rw [map_sub, map_sub, hbase, hscalar]
  have hconst (m : ℕ) : ∀ a ha, EqBelow m (f (constant a ha)) (g (constant a ha)) := by
    induction m with
    | zero => intro a ha; exact eqBelow_zero _ _
    | succ m ih =>
      intro a ha
      obtain ⟨b, hb, h⟩ := constant_split a ha
      rw [h, map_add, map_add, map_mul, map_mul, ← hbase', ← hscalar]
      exact (EqBelow.refl _).add (eqBelow_mul_succ hbase₀ (ih b hb))
  have hall (m : ℕ) : ∀ F, EqBelow m (f F) (g F) := by
    induction m with
    | zero => intro F; exact eqBelow_zero _ _
    | succ m ih =>
      intro F
      conv_lhs => rw [series_split F]
      conv_rhs => rw [series_split F]
      rw [map_add, map_add, map_mul, map_mul, ← htrans]
      exact (hconst (m + 1) _ _).add (eqBelow_mul_succ htrans₀ (ih (shift F)))
  ext F m
  exact hall (m + 1) F m (Nat.lt_succ_self m)

/-- A second Taylor pullback composes with the first by substituting the two coordinate
images. The first substitution has locally analytic coefficients. The second can have
arbitrary coefficients because they are only evaluated at the target point. -/
theorem pull_comp_at {Z V Z' V' F : Series} {z : ℂ}
    (hZ : ∀ j, AnalyticAt ℂ (coeff j Z) (coeff 0 Z' z))
    (hV : ∀ j, AnalyticAt ℂ (coeff j V) (coeff 0 Z' z))
    (hV₀ : coeff 0 V =ᶠ[𝓝 (coeff 0 Z' z)] 0) (hV' : coeff 0 V' z = 0)
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) (coeff 0 Z (coeff 0 Z' z))) :
    sameAt z (pull Z' V' (pull Z V F)) (pull (pull Z' V' Z) (pull Z' V' V) F) := by
  let x := coeff 0 Z' z
  let c := coeff 0 Z x
  have hx : coeff 0 (pull Z' V' Z) z = c := coeff_zero_pull _ _ _ _
  have hv : coeff 0 (pull Z' V' V) z = 0 := (coeff_zero_pull _ _ _ _).trans hV₀.eq_of_nhds
  let f := compoundPull Z V Z' V' z x rfl hZ hV hV₀ hV'
  let g := pullHomAtCenter (pull Z' V' Z) (pull Z' V' V) z c hv hx
  have hf (G : coeffsAnalytic c) (m : ℕ) :
      coeff m (f G) = coeff m (pull Z' V' (pull Z V G.val)) z := by
    change coeff m (pullHomAtCenter Z' V' z x hV' rfl (pullToAnalytic Z V x hZ hV G)) = _
    rw [coeff_pullHomAtCenter]
    rfl
  have hg (G : coeffsAnalytic c) (m : ℕ) :
      coeff m (g G) = coeff m (pull (pull Z' V' Z) (pull Z' V' V) G.val) z :=
    coeff_pullHomAtCenter hv hx G m
  have hscalar : ∀ a : ℂ, f (constant (fun _ ↦ a) analyticAt_const) =
      g (constant (fun _ ↦ a) analyticAt_const) := by
    intro a
    apply PowerSeries.ext
    intro m
    rw [hf, hg]
    simp only [constant, pull_scalar]
  have hbase : f coordinate = g coordinate := by
    apply PowerSeries.ext
    intro m
    rw [hf, hg]
    change coeff m (pull Z' V' (pull Z V base)) z =
      coeff m (pull (pull Z' V' Z) (pull Z' V' V) base) z
    rw [pull_base_eq, pull_base_eq]
  have hbase₀ : coeff 0 (f (coordinate - constant (fun _ ↦ c) analyticAt_const)) = 0 := by
    rw [map_sub, map_sub, hbase, hscalar, hg, hg]
    change
      (coeff 0 (pull (pull Z' V' Z) (pull Z' V' V) base) -
        coeff 0 (pull (pull Z' V' Z) (pull Z' V' V) (C (fun _ ↦ c)))) z = 0
    rw [pull_base_eq, pull_scalar, coeff_zero_C]
    exact sub_eq_zero.mpr hx
  have htrans_at (m : ℕ) : coeff m (f transverse) = coeff m (pull Z' V' V) z := by
    rw [hf]
    apply coeff_pull_congr
    intro j _
    filter_upwards [hV₀] with y hy
    exact pull_X_at hy j
  have htrans : f transverse = g transverse := by
    apply PowerSeries.ext
    intro m
    rw [htrans_at, hg]
    exact (pull_X_at hv m).symm
  have hf_eq_g := hom_ext f g hscalar hbase hbase₀ htrans
    ((htrans_at 0).trans hv)
  intro m
  rw [← hf ⟨F, hF⟩ m, ← hg ⟨F, hF⟩ m, hf_eq_g]

/-- Local composition on a target set with the intermediate images lying in an open set. -/
theorem pull_comp {U W T : Set ℂ} {Z V Z' V' F : Series}
    (hU : IsOpen U) (hW : IsOpen W)
    (hZZ' : Set.MapsTo (coeff 0 Z') T W) (hZ₀ : Set.MapsTo (coeff 0 Z) W U)
    (hZ : hol W Z) (hV : hol W V) (hV₀ : ∀ x ∈ W, coeff 0 V x = 0)
    (hV' : ∀ z ∈ T, coeff 0 V' z = 0) (hF : hol U F) :
    sameOn T (pull Z' V' (pull Z V F)) (pull (pull Z' V' Z) (pull Z' V' V) F) := by
  intro z hz
  have hw := hW.mem_nhds (hZZ' hz)
  have hu := hU.mem_nhds (hZ₀ (hZZ' hz))
  exact pull_comp_at (fun j ↦ (hZ j).analyticAt hw) (fun j ↦ (hV j).analyticAt hw)
    (Filter.mem_of_superset hw fun x hx ↦ hV₀ x hx) (hV' z hz) (fun j ↦ (hF j).analyticAt hu)

-- A coefficient depending on the base coordinate sees both positive base increments.
example : coeff 2 (pull (base + X) X (pull (base + X) X (base * X))) 2 = 2 := by
  let Z : Series := base + X
  let V : Series := X
  let F : Series := base * X
  have hZ (x : ℂ) : ∀ j, AnalyticAt ℂ (coeff j Z) x :=
    ((coordinate : coeffsAnalytic x) + transverse).property
  have hV (x : ℂ) : ∀ j, AnalyticAt ℂ (coeff j V) x := (transverse : coeffsAnalytic x).property
  have hF (x : ℂ) : ∀ j, AnalyticAt ℂ (coeff j F) x :=
    ((coordinate : coeffsAnalytic x) * transverse).property
  have hV₀ : coeff 0 V = 0 := coeff_zero_X
  have h := pull_comp_at (Z := Z) (V := V) (Z' := Z) (V' := V) (F := F) (z := 2)
    (hZ _) (hV _) (hV₀ ▸ EventuallyEq.rfl) (congrFun hV₀ _) (hF _)
  let Z₂ := pull Z V Z
  let V₂ := pull Z V V
  have hV₂ : V₂ = X := by
    ext m x
    exact pull_X_at (Z := Z) (congrFun hV₀ x) m
  have hZ₂ : coeff 1 Z₂ 2 = 2 := by
    have h₁ := pull_add_at (Z := Z) (V := V) (F := base) (G := X) (z := 2)
      ((coordinate : coeffsAnalytic (coeff 0 Z 2)).property) (hV _) 1
    have hPX : pull Z V X = X := hV₂
    rw [pull_base_eq, hPX, map_add, Pi.add_apply] at h₁
    change coeff 1 Z₂ 2 = _ at h₁
    convert h₁ using 1
    norm_num [Z, base, coeff_C]
  change coeff 2 (pull Z V (pull Z V F)) 2 = _
  rw [h 2]
  change coeff 2 (pull Z₂ V₂ (base * X)) 2 = _
  rw [hV₂]
  have hM := pull_mul_at (Z := Z₂) (V := X) (F := base) (G := X) (z := 2)
    (congrFun hV₀ _) (coordinate : coeffsAnalytic (coeff 0 Z₂ 2)).property (hV _) 2
  rw [pull_base_eq] at hM
  have hX₂ : pull Z₂ X X = X := by
    ext m x
    exact pull_X_at (Z := Z₂) (congrFun hV₀ x) m
  rw [hX₂] at hM
  rw [hM]
  have hshift := coeff_mul_X_pow Z₂ 1 1
  rw [pow_one] at hshift
  rw [hshift, hZ₂]

end EllipticNeighborhoods.Series
