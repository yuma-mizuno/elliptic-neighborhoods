module

public import FormalNeighborhoods.Formal.Wall.Splitting
public import FormalNeighborhoods.Formal.Chart.Discrepancy
public import FormalNeighborhoods.Formal.Chart.Periodic

/-!
# Finite stages of the marked wall normal form

A wall stage records the wall rows and chart through a fixed transverse order. Its next obstruction lies in the periodic deck discrepancy, and splitting that discrepancy prescribes the next row.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm Finset

variable {d : Data} {μ : ℝ} {m : ℕ}

private theorem kappa_nonzero : kappa ≠ 0 := by
  unfold kappa
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

private theorem poleDerivative_shift (τ z : ℂ) : poleDerivative (fun w : ℂ ↦ w + τ) z = kappa⁻¹ := by
  have h : HasDerivAt (fun w : ℂ ↦ w + τ) 1 z := (hasDerivAt_id z).add_const τ
  rw [poleDerivative, h.deriv, one_div]

theorem standardChart_wall_update {h k : Walls d} (hm : 0 < m) (hprev : ∀ j < m, h j = k j)
    {ss : List ℚ} (hs : IsSlopeList d μ m ss) (z : ℂ) :
    coeff m (standardChart h μ).Z z - coeff m (standardChart k μ).Z z =
      ((m : ℂ) / kappa) * wallDegree (h-k) m ss z := by
  have hF : coeff 0 (deckNumerator d 0 Series.base) = fun w ↦ w + d.τ := by
    funext w
    simp [Series.base]
  have hZ := (standardChart_agree h hs).1 m (Nat.lt_succ_self m)
  have hZ' := (standardChart_agree k hs).1 m (Nat.lt_succ_self m)
  rw [hZ, hZ']
  change coeff m (poleStandardStep h ss 0 Series.base) z -
    coeff m (poleStandardStep k ss 0 Series.base) z = _
  rw [poleStandardStep_top_difference hm hprev ss 0 Series.base z hF]
  have he (s : ℚ) : (m : ℂ) * (coeff m (wall h s) z - coeff m (wall k s) z) *
      poleDerivative (fun w : ℂ ↦ w + d.τ) z +
      (poleDerivative (coeff m (wall h s)) z - poleDerivative (coeff m (wall k s)) z) *
        ((0 : ℂ) * (z + d.τ)) = (m : ℂ) / kappa * coeff m (wall (h-k) s) z := by
    simp only [coeff_wall_sub, Pi.sub_apply, zero_mul, mul_zero, add_zero,
      poleDerivative_shift, div_eq_mul_inv]
    ring
  push_cast
  simp_rw [he, wallDegree, List.sum_map_mul_left]

private theorem monomial_below (m : ℕ) (g : ℂ → ℂ) : AgreeBelow m (monomial m g) 0 := by
  intro j hj
  rw [coeff_monomial, ite_eq_right hj.ne, map_zero]

private theorem poisson_monomial_shift_coeff (m : ℕ) (g : ℂ → ℂ) {F : Series} {τ : ℂ}
    (hF : coeff 0 F = fun w ↦ w + τ) (z : ℂ) :
    coeff m (poisson (monomial m g) F) z = (m : ℂ) * g z / kappa := by
  rw [poisson, coeff_ad_apply, Finset.sum_eq_single (m, 0)]
  · rw [coeff_monomial, ite_eq_left rfl, hF, poleDerivative_shift]
    simp [div_eq_mul_inv]
  · intro j hj hne
    have hsum := Finset.mem_antidiagonal.mp hj
    have hlt : j.1 < m := by by_contra! h; exact hne (Prod.ext (by omega) (by omega))
    simp only [coeff_monomial, hlt.ne, ↓reduceIte, Pi.zero_apply, poleDerivative_zero, mul_zero,
      zero_mul, sub_self]
  · simp

private theorem mono_flow_Z_below (hm : 0 < m) (g : ℂ → ℂ) :
    AgreeBelow m (flowChart (monomial m g)).Z Series.base :=
  poleFlow_identity_below (k := 0) 0 hm (monomial_below m g) (agreeBelow_zero _ _)

private theorem mono_flow_R_below (hm : 0 < m) (g : ℂ → ℂ) :
    AgreeBelow m (flowChart (monomial m g)).R 1 := by
  apply AgreeBelow.of_x_mul_series
  rw [flowChart_transverse, mul_one]
  exact poleFlow_identity_below 0 hm (monomial_below m g) ((agreeBelow_one_iff _ _).mpr (by simp))

private theorem mono_flow_shift_top (hm : 0 < m) (g : ℂ → ℂ) {F : Series} {τ : ℂ}
    (hF : coeff 0 F = fun w ↦ w + τ) (z : ℂ) :
    coeff m (poleFlow 0 (monomial m g) F) z = coeff m F z + (m : ℂ) * g z / kappa := by
  have he := poleFlow_leading (k := 0) 0 hm (monomial_below m g) (agreeBelow_zero F 0)
    m (by omega)
  rw [he, map_add, Pi.add_apply, poisson_monomial_shift_coeff m g hF]

private theorem mono_flow_Z_top (hm : 0 < m) (g : ℂ → ℂ) (z : ℂ) :
    coeff m (flowChart (monomial m g)).Z z = (m : ℂ) * g z / kappa := by
  have h : coeff 0 Series.base = fun w ↦ w + (0 : ℂ) := by
    rw [Series.base, coeff_zero_C]
    funext w
    simp
  change coeff m (poleFlow 0 (monomial m g) Series.base) z = _
  rw [mono_flow_shift_top hm g h, Series.base, coeff_C, ite_eq_right hm.ne']
  simp

/-- The volume and intertwining equations for a marked wall normal form through a finite
transverse order. -/
structure WallStage (G : ChartMap) (u : Series) (c : ℂ → ℂ) (h : Walls d)
    (μ : ℝ) (m : ℕ) (B : ChartMap) : Prop where
  entireZ : Entire B.Z
  entireR : Entire B.R
  periodicZ : PeriodicSeries (B.Z - Series.base)
  periodicR : PeriodicSeries B.R
  leadingZ : coeff 0 B.Z = id
  leadingR : coeff 0 B.R = c
  volume : B.logJac = u * B.R
  base_agree : AgreeBelow m (G.act B.Z) (B.act (standardChart h μ).Z)

theorem WallStage.geometry {G B : ChartMap} {u : Series} {c : ℂ → ℂ} {h : Walls d}
    (stage : WallStage G u c h μ m B) (eGZ : Entire G.Z) (eGR : Entire G.R)
    (hGZ : coeff 0 G.Z = fun z ↦ z + d.τ) (hMark : ∀ z, coeff 0 G.R z * c (z+d.τ) = d.factor (0,1) z * c z)
    (u₀ : coeff 0 u = 1) (hVol : G.IsVolume u) :
    AgreeBelow m ((G.compose B).R) ((B.compose (standardChart h μ)).R) := by
  let S := standardChart h μ
  have hS := standardChart_regular h μ
  have hSZ := (standardChart_leading h μ).1
  have hSR : coeff 0 S.R = d.factor (0,1) := (standardChart_leading h μ).2
  apply ChartMap.normal_agree_of_base u₀ stage.base_agree
  · funext z
    change coeff 0 (G.R * G.act B.R) z = coeff 0 (B.R * B.act S.R) z
    have he (P Q : Series) : coeff 0 (P*Q) = coeff 0 P * coeff 0 Q := by simp
    simp only [he, Pi.mul_apply, ChartMap.act, Series.coeff_zero_pull, hGZ, stage.leadingZ,
      stage.leadingR, hSR, id_eq]
    exact (hMark z).trans (mul_comm _ _)
  · exact G.act_entire eGZ eGR stage.entireZ
  · exact B.act_entire stage.entireZ stage.entireR hS.1
  · funext z
    change coeff 0 (G.act B.Z) z = _
    rw [ChartMap.act, Series.coeff_zero_pull, stage.leadingZ, hGZ, id_eq]
  · exact G.compose_invariantVolume eGZ eGR stage.entireZ stage.entireR hVol stage.volume
  · exact B.compose_carriesVolume stage.entireZ stage.entireR hS.1 hS.2.1 stage.volume (standardChart_logJac h μ)

theorem ChartMap.act_difference_top (A : ChartMap) {F G : Series} (eF : Entire F) (eG : Entire G)
    (hFG : AgreeBelow m F G) (z : ℂ) :
    coeff m (A.act F) z - coeff m (A.act G) z =
      (coeff m F (coeff 0 A.Z z) - coeff m G (coeff 0 A.Z z)) * (coeff 0 A.R z)^m := by
  rw [← Pi.sub_apply, ← map_sub, ← A.act_sub eF eG,
    A.act_at_order (agreeBelow_sub_zero_iff.mpr hFG), map_sub, Pi.sub_apply]

/-- The normalized difference between the degree-`m` base coefficients of the two compositions in
the chart intertwining equation. -/
def WallStage.discrepancy (G B : ChartMap) (c : ℂ → ℂ) (h : Walls d) (μ : ℝ) (m : ℕ)
    (z : ℂ) : ℂ :=
  (kappa / m) * ((coeff m (G.compose B).Z z - coeff m (B.compose (standardChart h μ)).Z z) / (c z)^m)

theorem WallStage.discrepancy_regular {G B : ChartMap} {u : Series} {c : ℂ → ℂ} {h : Walls d}
    (stage : WallStage G u c h μ m B) (eGZ : Entire G.Z) (eGR : Entire G.R)
    (pGZ : PeriodicSeries (G.Z - Series.base)) (pGR : PeriodicSeries G.R)
    (cNZ : ∀ z, c z ≠ 0) :
    Differentiable ℂ (WallStage.discrepancy G B c h μ m) ∧
      Function.Periodic (WallStage.discrepancy G B c h μ m) 1 := by
  classical
  let S := standardChart h μ
  let A := G.compose B
  let T := B.compose S
  have eSZ : Entire S.Z := (standardChart_regular h μ).1


  have eAZ : Entire A.Z := G.act_entire eGZ eGR stage.entireZ
  have eTZ : Entire T.Z := B.act_entire stage.entireZ stage.entireR eSZ
  have pAZ := (ChartMap.compose_periodic stage.entireZ pGZ pGR stage.periodicZ stage.periodicR).1
  have pTZ := (ChartMap.compose_periodic eSZ stage.periodicZ stage.periodicR
    (standardChart_regular h μ).2.2.1 (standardChart_regular h μ).2.2.2).1
  let Δ := fun z ↦ coeff m A.Z z - coeff m T.Z z
  have eΔ (z : ℂ) : AnalyticAt ℂ Δ z := (eAZ m z).sub (eTZ m z)
  have pΔ : Function.Periodic Δ 1 := by
    intro z
    have h₁ := pAZ m z
    have h₂ := pTZ m z
    simp only [map_sub, Pi.sub_apply] at h₁ h₂
    change coeff m (G.act B.Z) (z+1) - coeff m (B.act S.Z) (z+1) = _
    change coeff m A.Z (z+1) - coeff m T.Z (z+1) = coeff m A.Z z - coeff m T.Z z
    linear_combination h₁ - h₂
  have eC (z : ℂ) : AnalyticAt ℂ c z := by
    rw [← stage.leadingR]
    exact stage.entireR 0 z
  have pC : Function.Periodic c 1 := stage.leadingR ▸ stage.periodicR 0
  let R (z : ℂ) := (kappa / m) * (Δ z / (c z)^m)
  have eR : Differentiable ℂ R := fun z ↦
    (analyticAt_const.mul ((eΔ z).div ((eC z).pow m) (pow_ne_zero m (cNZ z)))).differentiableAt
  have pR : Function.Periodic R 1 := fun z ↦ by simp only [R, pΔ z, pC z]
  exact ⟨eR, pR⟩

theorem WallStage.next_of_split {G B : ChartMap} {u : Series} {c : ℂ → ℂ} {h : Walls d} (hm : 0 < m)
    (stage : WallStage G u c h μ m B) (eGZ : Entire G.Z) (eGR : Entire G.R)
    (hGZ : coeff 0 G.Z = fun z ↦ z + d.τ) (hMark : ∀ z, coeff 0 G.R z * c (z+d.τ) = d.factor (0,1) z * c z)
    (cNZ : ∀ z, c z ≠ 0) {ss : List ℚ} (hs : IsSlopeList d μ m ss)
    {r : Fin (d.n*m) → ℂ} {K : ℂ → ℂ} (eK : Differentiable ℂ K) (pK : Function.Periodic K 1)
    (hK : ∀ z, WallStage.discrepancy G B c h μ m z + K z -
      d.factor (0, 1) z ^ m * K (z + d.τ) = wallDegree (Pi.single m r) m ss z) :
    let B' := B.compose (flowChart (monomial m (-K)))
    WallStage G u c (h + Pi.single m r) μ (m+1) B' ∧
      AgreeBelow m B'.Z B.Z ∧ AgreeBelow m B'.R B.R := by
  classical
  let S := standardChart h μ
  let A := G.compose B
  let T := B.compose S
  have eSZ : Entire S.Z := (standardChart_regular h μ).1


  have eAZ : Entire A.Z := G.act_entire eGZ eGR stage.entireZ
  have eTZ : Entire T.Z := B.act_entire stage.entireZ stage.entireR eSZ
  let Δ := fun z ↦ coeff m A.Z z - coeff m T.Z z
  let R := WallStage.discrepancy G B c h μ m
  let Q : Series := monomial m (-K)
  let C := flowChart Q
  let B' := B.compose C
  let h' := h + Pi.single m r
  let S' := standardChart h' μ
  have eQ : Entire Q := fun j z ↦ by
    rw [coeff_monomial]
    split_ifs
    · exact (eK.analyticAt z).neg
    · exact analyticAt_const
  have pQ : PeriodicSeries Q := by
    intro j z
    rw [coeff_monomial]
    split_ifs
    · have he : K (z + 1) = K z := pK z
      simp only [Pi.neg_apply, he]
    · rfl
  have hQ₀ : coeff 0 Q = 0 := (monomial_below _ _ 0 hm).trans (map_zero _)
  have hC := flowChart_regular eQ pQ
  have hCl : C.logJac = C.R := flowChart_logJac eQ hQ₀
  have hCZ : AgreeBelow m C.Z Series.base := mono_flow_Z_below hm (-K)
  have hCR : AgreeBelow m C.R 1 := mono_flow_R_below hm (-K)
  have hBZ : AgreeBelow m B'.Z B.Z := by
    change AgreeBelow m (B.act C.Z) B.Z
    rw [← B.act_base]
    exact B.act_agree hCZ
  have hBR : AgreeBelow m B'.R B.R := by
    change AgreeBelow m (B.R * B.act C.R) B.R
    have h := (AgreeBelow.refl m B.R).mul (B.act_agree hCR)
    rwa [B.act_one, mul_one] at h
  have hS' := standardChart_regular h' μ
  have hPrev (j : ℕ) (hj : j < m) : h' j = h j := by simp [h', Pi.single_eq_of_ne hj.ne]
  have hS : AgreeBelow m S'.Z S.Z := by
    have he := poleStandardStep_agree hPrev ss 0 Series.base
    have hA := (standardChart_agree h' hs).1.mono (Nat.le_succ m)
    have hB := (standardChart_agree h hs).1.mono (Nat.le_succ m)
    exact hA.trans (he.trans hB.symm)
  have hTop (z : ℂ) : coeff m S'.Z z - coeff m S.Z z =
      (m : ℂ) / kappa * wallDegree (Pi.single m r) m ss z := by
    have he := standardChart_wall_update hm hPrev hs z
    rwa [show h' - h = Pi.single m r by simp [h', add_sub_cancel_left]] at he
  have hE : AgreeBelow m (C.act S'.Z) S.Z := by
    rw [flowChart_substitution eQ hQ₀ hS'.1]
    exact (poleFlow_identity_below (k := 0) 0 hm (monomial_below _ _) (agreeBelow_zero _ _)).trans hS
  have hA₀ : coeff 0 A.Z = fun z ↦ z + d.τ := by
    funext z
    change coeff 0 (G.act B.Z) z = _
    rw [ChartMap.act, Series.coeff_zero_pull, stage.leadingZ, hGZ, id_eq]
  have hAR (z : ℂ) : coeff 0 A.R z = d.factor (0,1) z * c z := by
    have h : coeff 0 (G.R * G.act B.R) = coeff 0 G.R * coeff 0 (G.act B.R) := by simp
    change coeff 0 (G.R * G.act B.R) z = _
    rw [h, Pi.mul_apply, ChartMap.act, Series.coeff_zero_pull, hGZ, stage.leadingR]
    exact hMark z
  have hLeft (z : ℂ) : coeff m (G.act B'.Z) z - coeff m A.Z z =
      (m : ℂ) / kappa * (-K (z+d.τ)) * (d.factor (0,1) z * c z)^m := by
    rw [← A.act_base]
    change coeff m (G.act (B.act C.Z)) z - coeff m (A.act Series.base) z = _
    rw [← G.compose_act stage.entireZ stage.entireR hC.1,
      A.act_difference_top hC.1 Entire.base hCZ, hA₀, hAR, Series.base, coeff_C, ite_eq_right hm.ne']
    have he := mono_flow_Z_top hm (-K) (z + d.τ)
    change coeff m C.Z (z+d.τ) = _ at he
    rw [he]
    simp only [Pi.neg_apply, Pi.zero_apply, sub_zero]
    ring
  have hRight (z : ℂ) : coeff m (B'.act S'.Z) z - coeff m T.Z z =
      (m : ℂ) / kappa * (wallDegree (Pi.single m r) m ss z - K z) * (c z)^m := by
    change coeff m ((B.compose C).act S'.Z) z - coeff m (B.act S.Z) z = _
    rw [B.compose_act hC.1 hC.2.1 hS'.1,
      B.act_difference_top (C.act_entire hC.1 hC.2.1 hS'.1) eSZ hE, stage.leadingZ, id_eq, stage.leadingR,
      flowChart_substitution eQ hQ₀ hS'.1,
      mono_flow_shift_top hm (-K) (standardChart_leading h' μ).1,
      add_sub_right_comm, hTop z]
    simp only [Pi.neg_apply]
    ring
  obtain ⟨pBZ,pBR⟩ := ChartMap.compose_periodic hC.1 stage.periodicZ stage.periodicR hC.2.2.1 hC.2.2.2
  refine ⟨⟨B.act_entire stage.entireZ stage.entireR hC.1,
    stage.entireR.mul (B.act_entire stage.entireZ stage.entireR hC.2.1), pBZ, pBR, ?_, ?_,
    B.compose_carriesVolume stage.entireZ stage.entireR hC.1 hC.2.1 stage.volume hCl, ?_⟩, hBZ, hBR⟩
  · funext z
    change coeff 0 (B.act C.Z) z = z
    rw [ChartMap.act, Series.coeff_zero_pull, (flowChart_leading Q hQ₀).1, stage.leadingZ]
    rfl
  · funext z
    have h : coeff 0 (B.R * B.act C.R) = coeff 0 B.R * coeff 0 (B.act C.R) := by simp
    change coeff 0 (B.R * B.act C.R) z = _
    rw [h, Pi.mul_apply, stage.leadingR, ChartMap.act, Series.coeff_zero_pull, (flowChart_leading Q hQ₀).2,
      Pi.one_apply, mul_one]
  · intro j hj
    rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hj' | hEq
    · have hL := G.act_agree hBZ
      rw [hL j hj', stage.base_agree j hj', B.compose_act hC.1 hC.2.1 hS'.1,
        B.act_agree hE j hj']
    · subst j
      funext z
      have hLeft := hLeft z
      have hRight := hRight z
      have hSolve := hK z
      change R z + K z - d.factor (0,1) z ^ m * K (z+d.τ) = wallDegree (Pi.single m r) m ss z at hSolve
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have he : (m : ℂ) / kappa * R z * (c z)^m = Δ z := by
        dsimp only [R, discrepancy, Δ, A, T, S]
        field_simp [hmC, kappa_nonzero, pow_ne_zero m (cNZ z)]
      dsimp only [Δ] at he
      rw [mul_pow] at hLeft
      linear_combination hLeft - hRight - he + ((m : ℂ) / kappa * (c z)^m) * hSolve

/-- A normalization through height `m - 1` extends through height `m` by adding one wall row and
correcting the top chart coefficients. -/
theorem WallStage.next {G B : ChartMap} {u : Series} {c : ℂ → ℂ} {h : Walls d} (hm : 0 < m)
    (stage : WallStage G u c h μ m B) (eGZ : Entire G.Z) (eGR : Entire G.R)
    (pGZ : PeriodicSeries (G.Z - Series.base)) (pGR : PeriodicSeries G.R)
    (hGZ : coeff 0 G.Z = fun z ↦ z + d.τ) (hMark : ∀ z, coeff 0 G.R z * c (z+d.τ) = d.factor (0,1) z * c z)
    (cNZ : ∀ z, c z ≠ 0) :
    ∃ r : Fin (d.n*m) → ℂ, ∃ B' : ChartMap, WallStage G u c (h + Pi.single m r) μ (m+1) B' ∧
      AgreeBelow m B'.Z B.Z ∧ AgreeBelow m B'.R B.R := by
  obtain ⟨eR, pR⟩ := stage.discrepancy_regular eGZ eGR pGZ pGR cNZ
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ m
  obtain ⟨⟨r,K⟩, ⟨eK,pK,hK⟩, _⟩ := wall_degree_split hm hs eR pR
  exact ⟨r, _, stage.next_of_split hm eGZ eGR hGZ hMark cNZ hs eK pK hK⟩

end FormalNeighborhoods
