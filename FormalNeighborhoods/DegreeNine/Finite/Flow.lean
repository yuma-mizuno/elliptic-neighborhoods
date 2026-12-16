module

public import FormalNeighborhoods.DegreeNine.Finite.Action

/-!
# Finite exponentiation of a ray action

A positive-height ray raises transverse degree, so its exponential on a
fixed jet has finitely many terms. The finite rational jet agrees with the
formal cusp wall flow to the height-dependent Laurent cutoffs.
-/

@[expose] public section
namespace DegreeNine.Finite

open FormalNeighborhoods.LaurentDifference

/-- Add one jet to the accumulator of the finite flow sum. -/
def addJet (U V : Jet) (_ : ℕ) := V.add U

/-- The truncated exponential of the ray action on a finite jet. -/
def flow (U : Jet) (H : Ray) (a height top : ℕ) : Jet :=
  ((List.range height).foldl (init := (U,U)) fun (cur,out) i ↦
    let next := ad cur H a height top (i+1)
    (next,addJet out next top)).2

noncomputable section

theorem jetCutoff_eq (m j : ℕ) : jetCutoff m j = cutoff m+120+1215*(m : ℤ)-1215*j := by
  unfold jetCutoff
  ring

/-- Agreement of a finite jet with a formal cusp jet through the assigned cusp cutoff at every
retained radial order. -/
def JetCutAgree (M top : ℕ) (U V : ℕ → ℤ → CuspSeries) : Prop :=
  ∀ j ≤ M, ∀ p : ℤ, CuspAgree (jetCutoff top j) (U j p) (V j p)

/-- The cusp-order lower bounds on the coefficients of a finite ray. -/
def RayLower (H : Ray) : Prop :=
  ∀ x ∈ H, ((-(1215 : ℤ)*x.1 : ℤ) : WithTop ℤ) ≤ x.2.2.series.orderTop

private theorem scalar_order (r : ℚ) : 0 ≤ (cuspConstant r).orderTop := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro n hn
  change (HahnSeries.single 0 r).coeff n = 0
  have h : n < 0 := by exact_mod_cast hn
  exact HahnSeries.coeff_single_of_ne h.ne

theorem rayIndexedAction_precision {H : Ray} (hH : RayLower H) (a i M top : ℕ)
    {U V : ℕ → ℤ → CuspSeries} (hU : CuspJetLower M 1215 U) (hV : CuspJetLower M 1215 V)
    (hUV : JetCutAgree M top U V) :
    CuspJetLower M 1215 (rayIndexedAction H a i U) ∧ CuspJetLower M 1215 (rayIndexedAction H a i V) ∧
      JetCutAgree M top (rayIndexedAction H a i U) (rayIndexedAction H a i V) := by
  let term (j : ℕ) (p : ℤ) (x : ℕ × ℤ × Poly) (F : ℕ → ℤ → CuspSeries) :=
    if x.1 ≤ j then cuspConstant (((x.1 : ℚ)*((p+x.2.1 : ℤ) : ℚ)
        +(x.2.1 : ℚ)*(((j-x.1 : ℕ) : ℚ)-a))/i) *
      (F (j-x.1) (p+x.2.1)*x.2.2.series) else 0
  have term_order (j : ℕ) (hj : j ≤ M) (p : ℤ) (x : ℕ × ℤ × Poly) (hx : x ∈ H)
      (F : ℕ → ℤ → CuspSeries) (hF : CuspJetLower M 1215 F) :
      ((-(1215 : ℤ)*j : ℤ) : WithTop ℤ) ≤ (term j p x F).orderTop := by
    by_cases h : x.1 ≤ j
    · simp only [term,ite_eq_left h]
      have hOrder := (add_le_add (hF (j-x.1) (by omega) (p+x.2.1)) (hH x hx)).trans HahnSeries.orderTop_add_le_mul
      have he : -(1215 : ℤ)*(j-x.1 : ℕ) + -(1215 : ℤ)*x.1 = -(1215 : ℤ)*j := by
        push_cast [Nat.cast_sub h]
        ring
      rw [← WithTop.coe_add,he] at hOrder
      simpa only [zero_add] using (add_le_add (scalar_order _) hOrder).trans HahnSeries.orderTop_add_le_mul
    · simp [term,h]
  have hLower (F : ℕ → ℤ → CuspSeries) (hF : CuspJetLower M 1215 F) :
      CuspJetLower M 1215 (rayIndexedAction H a i F) := by
    intro j hj p
    apply HahnSeries.le_orderTop_iff_forall.mpr
    intro d hd
    change ((H.map (fun x ↦ term j p x F)).sum).coeff d = 0
    generalize hL : H = xs
    have hMem : ∀ x ∈ xs, x ∈ H := fun x hx ↦ hL ▸ hx
    clear hL
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_orderTop (hd.trans_le (term_order j hj p x (hMem x (by simp)) F hF)),
        ih (fun y hy ↦ hMem y (by simp [hy])),add_zero]
  refine ⟨hLower U hU,hLower V hV,fun j hj p d hd ↦ ?_⟩
  have hTerm (x : ℕ × ℤ × Poly) (hx : x ∈ H) :
      (term j p x U).coeff d = (term j p x V).coeff d := by
    by_cases h : x.1 ≤ j
    · simp only [term,ite_eq_left h]
      have hCut : jetCutoff top j - (-(1215 : ℤ)*x.1) = jetCutoff top (j-x.1) := by
        rw [jetCutoff_eq,jetCutoff_eq]
        push_cast [Nat.cast_sub h]
        ring
      have hMul : CuspAgree (jetCutoff top j-0)
          (U (j-x.1) (p+x.2.1)*x.2.2.series) (V (j-x.1) (p+x.2.1)*x.2.2.series) := by
        rw [sub_zero]
        apply CuspAgree.mul (hU (j-x.1) (by omega) _) (hV (j-x.1) (by omega) _) (hH x hx) (hH x hx)
        · rw [hCut]
          exact hUV (j-x.1) (by omega) _
        · exact CuspAgree.refl _ _
      exact CuspAgree.shift hMul _ d hd
    · simp [term,h]
  change ((H.map (fun x ↦ term j p x U)).sum).coeff d =
    ((H.map (fun x ↦ term j p x V)).sum).coeff d
  generalize hL : H = xs
  have hMem : ∀ x ∈ xs, x ∈ H := fun x hx ↦ hL ▸ hx
  clear hL
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,HahnSeries.coeff_add,HahnSeries.coeff_add,
      hTerm x (hMem x (by simp)),ih (fun y hy ↦ hMem y (by simp [hy]))]

private theorem lower_of_jetCutAgree {M top : ℕ} (htop : top ≤ 5)
    {U V : ℕ → ℤ → CuspSeries} (hUV : JetCutAgree M top U V) (hV : CuspJetLower M 1215 V) :
    CuspJetLower M 1215 U := by
  intro j hj p
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro n hn
  have hN : n < -(1215 : ℤ)*j := by exact_mod_cast hn
  have hB : n ≤ jetCutoff top j := by
    rw [jetCutoff_eq]
    unfold cutoff
    omega
  rw [hUV j hj p n hB]
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hn.trans_le (hV j hj p))

theorem ad_precision {H : Ray} (hH : RayLower H) (a i M : ℕ) {top : ℕ} (htop : top ≤ 5)
    {U : Jet} {V : ℕ → ℤ → CuspSeries} (hV : CuspJetLower M 1215 V)
    (hUV : JetCutAgree M top U.series V) :
    CuspJetLower M 1215 (rayIndexedAction H a i V) ∧
      JetCutAgree M top (ad U H a M top i).series (rayIndexedAction H a i V) := by
  have hU := lower_of_jetCutAgree htop hUV hV
  obtain ⟨_,hLower,hA⟩ := rayIndexedAction_precision hH a i M top hU hV hUV
  exact ⟨hLower,fun j hj p ↦ (ad_agrees U H a M top i hj p).trans (hA j hj p)⟩

theorem addJet_precision {U V : Jet} {U' V' : ℕ → ℤ → CuspSeries} {M top : ℕ}
    (hU : CuspJetLower M 1215 U') (hV : CuspJetLower M 1215 V')
    (hU' : JetCutAgree M top U.series U') (hV' : JetCutAgree M top V.series V') :
    CuspJetLower M 1215 (U'+V') ∧ JetCutAgree M top (addJet U V top).series (U'+V') := by
  refine ⟨?_,fun j hj p d hd ↦ ?_⟩
  · intro j hj p
    apply HahnSeries.le_orderTop_iff_forall.mpr
    intro n hn
    change (U' j p+V' j p).coeff n = 0
    rw [HahnSeries.coeff_add,
      HahnSeries.coeff_eq_zero_of_lt_orderTop (hn.trans_le (hU j hj p)),
      HahnSeries.coeff_eq_zero_of_lt_orderTop (hn.trans_le (hV j hj p)),add_zero]
  · change ((V.add U).series j p).coeff d = (U' j p+V' j p).coeff d
    rw [Jet.series_add,add_comm]
    exact ((hU' j hj p).add (hV' j hj p)) d hd

/-- The literal successive Taylor terms, including division by the iteration index. -/
def rayExponential (H : Ray) (a : ℕ) (U : ℕ → ℤ → CuspSeries) : ℕ →
    (ℕ → ℤ → CuspSeries) × (ℕ → ℤ → CuspSeries)
  | 0 => (U,U)
  | n+1 =>
    let (cur,out) := rayExponential H a U n
    let next := rayIndexedAction H a (n+1) cur
    (next,out+next)

/-- A finite wall flow through radial order five preserves the assigned cusp precision and the
lower bounds on the formal jet. -/
theorem flow_precision {H : Ray} (hH : RayLower H) (a M : ℕ) {top : ℕ} (htop : top ≤ 5)
    {U : Jet} {V : ℕ → ℤ → CuspSeries} (hV : CuspJetLower M 1215 V)
    (hUV : JetCutAgree M top U.series V) :
    CuspJetLower M 1215 (rayExponential H a V M).2 ∧
      JetCutAgree M top (flow U H a M top).series (rayExponential H a V M).2 := by
  let action (st : Jet × Jet) (i : ℕ) :=
    let next := ad st.1 H a M top (i+1)
    (next,addJet st.2 next top)
  let F (n : ℕ) := (List.range n).foldl action (U,U)
  have hF (n : ℕ) :
      CuspJetLower M 1215 (rayExponential H a V n).1 ∧ CuspJetLower M 1215 (rayExponential H a V n).2 ∧
        JetCutAgree M top (F n).1.series (rayExponential H a V n).1 ∧
        JetCutAgree M top (F n).2.series (rayExponential H a V n).2 := by
    induction n with
    | zero => exact ⟨hV,hV,hUV,hUV⟩
    | succ n ih =>
      have hStep : F (n+1) = action (F n) n := by
        simp only [F,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [hStep,rayExponential]
      change CuspJetLower M 1215 (rayIndexedAction H a (n+1) (rayExponential H a V n).1) ∧
        CuspJetLower M 1215 ((rayExponential H a V n).2+rayIndexedAction H a (n+1) (rayExponential H a V n).1) ∧
        JetCutAgree M top (ad (F n).1 H a M top (n+1)).series
          (rayIndexedAction H a (n+1) (rayExponential H a V n).1) ∧
        JetCutAgree M top (addJet (F n).2 (ad (F n).1 H a M top (n+1)) top).series
          ((rayExponential H a V n).2+rayIndexedAction H a (n+1) (rayExponential H a V n).1)
      obtain ⟨hNext,hNext'⟩ := ad_precision hH a (n+1) M htop ih.1 ih.2.2.1
      obtain ⟨hOut,hOut'⟩ := addJet_precision ih.2.1 hNext ih.2.2.2 hNext'
      exact ⟨hNext,hOut,hNext',hOut'⟩
  exact ⟨(hF M).2.1,(hF M).2.2.2⟩

/-- The sum of cusp Laurent amplitudes of the stored ray terms at radial order `j`. -/
def rayAmplitude (H : List (ℕ × ℤ × Poly)) (j : ℕ) : CuspSeries :=
  (H.map fun x ↦ if x.1 = j then x.2.2.series else 0).sum

private theorem scalar_div (c i : ℚ) :
    cuspConstant (c/i) = (cuspConstant i)⁻¹ * cuspConstant c := by
  change HahnSeries.single 0 (c/i) = (HahnSeries.single 0 i : CuspSeries)⁻¹ * HahnSeries.single 0 c
  rw [HahnSeries.inv_single,neg_zero,HahnSeries.single_mul_single,zero_add,div_eq_mul_inv,mul_comm]

private theorem wallCuspAction_single (s : ℚ) (a h j : ℕ) (p : ℤ)
    (Q : CuspSeries) (U : ℕ → ℤ → CuspSeries) :
    wallCuspAction (fun k ↦ if h = k then Q else 0) s a U j p =
      if h ≤ j then Q*(cuspConstant ((h : ℚ)*((p+⌊s*h⌋ : ℤ) : ℚ)+(⌊s*h⌋ : ℚ)*(((j-h : ℕ) : ℚ)-a))*
        U (j-h) (p+⌊s*h⌋)) else 0 := by
  unfold wallCuspAction
  by_cases hh : h ≤ j
  · rw [ite_eq_left hh,Finset.sum_eq_single (h,j-h)]
    · simp
    · intro k hk hk'
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
      have hne : ¬ h = k.1 := by
        intro he'
        apply hk'
        exact Prod.ext he'.symm (by omega)
      simp [hne]
    · intro hBad
      exfalso
      exact hBad (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))
  · rw [ite_eq_right hh]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    have hne : ¬ h = k.1 := by omega
    simp [hne]

private theorem wallCuspAction_add (s : ℚ) (a : ℕ) (F G : ℕ → CuspSeries) (U : ℕ → ℤ → CuspSeries) :
    wallCuspAction (F+G) s a U = wallCuspAction F s a U + wallCuspAction G s a U := by
  funext j p
  simp only [wallCuspAction,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem rayIndexedAction_eq_wallCuspAction {H : Ray} {s : ℚ}
    (hH : ∀ x ∈ H, x.2.1 = ⌊s*x.1⌋) (a i : ℕ)
    (U : ℕ → ℤ → CuspSeries) :
    rayIndexedAction H a i U = fun j p ↦ (cuspConstant (i : ℚ))⁻¹ * wallCuspAction (rayAmplitude H) s a U j p := by
  funext j p
  unfold rayIndexedAction
  generalize he : H = xs
  have hxs : ∀ x ∈ xs, x.2.1 = ⌊s*x.1⌋ := fun x hx ↦ hH x (he ▸ hx)
  clear hH he H
  induction xs with
  | nil => simp [rayAmplitude,wallCuspAction]
  | cons x xs ih =>
    rcases x with ⟨h,l,Q⟩
    have hl := hxs (h,l,Q) (by simp)
    change l = ⌊s*h⌋ at hl
    subst l
    have he : rayAmplitude ((h,⌊s*h⌋,Q)::xs) = (fun k ↦ if h = k then Q.series else 0) + rayAmplitude xs := by
      funext k
      simp only [rayAmplitude,List.map_cons,List.sum_cons,Pi.add_apply]
    rw [he,wallCuspAction_add,Pi.add_apply,Pi.add_apply,mul_add,List.map_cons,List.sum_cons,
      ih (fun x hx ↦ hxs x (by simp [hx])), wallCuspAction_single]
    congr 1
    by_cases hj : h ≤ j
    · simp only [ite_eq_left hj,scalar_div]
      ring
    · simp [hj]

private theorem wallCuspAction_mul_scalar (s : ℚ) (a : ℕ) (H : ℕ → CuspSeries)
    (U : ℕ → ℤ → CuspSeries) (c : CuspSeries) :
    wallCuspAction H s a (fun j p ↦ c*U j p) = fun j p ↦ c*wallCuspAction H s a U j p := by
  funext j p
  simp only [wallCuspAction,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem cuspConstant_prod (c d : ℚ) : cuspConstant (c*d) = cuspConstant c*cuspConstant d := by
  change HahnSeries.single 0 (c*d) = (HahnSeries.single 0 c : CuspSeries)*HahnSeries.single 0 d
  rw [HahnSeries.single_mul_single,zero_add]

theorem rayExponential_series {H : Ray} {s : ℚ} (hH : ∀ x ∈ H, x.2.1 = ⌊s*x.1⌋) (a : ℕ)
    (U : ℕ → ℤ → CuspSeries) (n : ℕ) :
    let A := wallCuspAction (rayAmplitude H) s a
    (rayExponential H a U n).1 = (fun j p ↦ (cuspConstant (n.factorial : ℚ))⁻¹ * (A^[n] U) j p) ∧
      (rayExponential H a U n).2 =
        (fun j p ↦ ∑ i ∈ Finset.range (n+1), (cuspConstant (i.factorial : ℚ))⁻¹ * (A^[i] U) j p) := by
  let A := wallCuspAction (rayAmplitude H) s a
  induction n with
  | zero =>
    constructor <;> funext j p
    · simp [rayExponential]
    · simp [rayExponential]
  | succ n ih =>
    obtain ⟨hCur,hOut⟩ := ih
    have hCur' : (rayExponential H a U (n+1)).1 =
        (fun j p ↦ (cuspConstant ((n+1).factorial : ℚ))⁻¹ * (A^[n+1] U) j p) := by
      change rayIndexedAction H a (n+1) (rayExponential H a U n).1 = _
      rw [hCur,rayIndexedAction_eq_wallCuspAction hH a,wallCuspAction_mul_scalar]
      funext j p
      rw [Nat.factorial_succ,Nat.cast_mul,cuspConstant_prod,mul_inv_rev]
      simp only [Function.iterate_succ_apply',A]
      ring
    refine ⟨hCur',?_⟩
    change (rayExponential H a U n).2 + (rayExponential H a U (n+1)).1 = _
    rw [hOut,hCur']
    funext j p
    simp only [Pi.add_apply,Finset.sum_range_succ,A]

private theorem wallCuspAction_iterate_zero {H : ℕ → CuspSeries} (hH : H 0 = 0)
    (s : ℚ) (a : ℕ) (U : ℕ → ℤ → CuspSeries) {j n : ℕ} (hj : j < n) (p : ℤ) :
    ((wallCuspAction H s a)^[n] U) j p = 0 := by
  induction n generalizing j p with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply',wallCuspAction]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    by_cases h : k.1 = 0
    · simp [h,hH]
    · dsimp only
      rw [ih (j := k.2) (by omega)]
      simp

theorem rayExponential_eq_wallCuspFlow {H : Ray} {s : ℚ}
    (hH : ∀ x ∈ H, x.2.1 = ⌊s*x.1⌋) (hZero : rayAmplitude H 0 = 0)
    (a n : ℕ) (U : ℕ → ℤ → CuspSeries) {j : ℕ} (hj : j ≤ n) (p : ℤ) :
    (rayExponential H a U n).2 j p = wallCuspFlow (rayAmplitude H) s a U j p := by
  have h := (rayExponential_series hH a U n).2
  rw [h,wallCuspFlow]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj)) fun i hi₁ hi₂ ↦ ?_
  have hLT : j < i := by
    simp only [Finset.mem_range,_root_.not_lt] at hi₂
    omega
  rw [wallCuspAction_iterate_zero hZero s a U hLT,mul_zero]


end
end DegreeNine.Finite
