module

public import FormalNeighborhoods.Formal.Normalize.AtCut

/-!
# Uniqueness of marked wall normal forms

The chart equations at each finite height determine the associated wall stage. Their uniqueness gives uniqueness of the marked normalizing chart and wall sequence.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

variable {d : Data} {μ : ℝ} {G : ChartMap} {u : Series} {c : ℂ → ℂ}

theorem Normalizes.base_equation {h : Walls d} {B : ChartMap}
    (hB : Normalizes G u c h μ B) : G.act B.Z = B.act (standardChart h μ).Z := by
  obtain ⟨_, _, _, _, _, _, _, he⟩ := hB
  apply PowerSeries.ext
  intro j
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ j
  exact (PowerSeries.jet_eq_jet_iff.mp (he j ss hs).1 j (Nat.lt_succ_self j)).trans
    ((B.act_agree (standardChart_agree h hs).1) j (Nat.lt_succ_self j)).symm

private theorem kappa_nonzero : kappa ≠ 0 := by
  unfold kappa
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

theorem WallStage.unique {h k : Walls d} {B C : ChartMap} {M : ℕ} (hu : coeff 0 u = 1)
    (hGZ : coeff 0 G.Z = fun z ↦ z + d.τ)
    (hMark : ∀ z, coeff 0 G.R z * c (z+d.τ) = d.factor (0,1) z * c z)
    (cNZ : ∀ z, c z ≠ 0) (hB : WallStage G u c h μ M B) (hC : WallStage G u c k μ M C) :
    (∀ m < M, h m = k m) ∧ AgreeBelow M B.Z C.Z ∧ AgreeBelow M B.R C.R := by
  classical
  obtain ⟨eBZ, eBR, pBZ, pBR, hBZ₀, hBR₀, hBJ, hBaseB⟩ := hB
  obtain ⟨eCZ, eCR, pCZ, pCR, hCZ₀, hCR₀, hCJ, hBaseC⟩ := hC
  let S := standardChart h μ
  let T := standardChart k μ
  have eSZ : Entire S.Z := (standardChart_regular h μ).1
  have eTZ : Entire T.Z := (standardChart_regular k μ).1
  have hTZ₀ : coeff 0 T.Z = fun z ↦ z + d.τ := (standardChart_leading k μ).1
  have hBZbase : coeff 0 B.Z = fun z ↦ z + (0 : ℂ) := by funext z; rw [hBZ₀, id_eq, add_zero]
  have both (m : ℕ) : m < M → h m = k m ∧ coeff m B.Z = coeff m C.Z := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmM
      by_cases hm : m = 0
      · subst m
        exact ⟨funext (fun j ↦ by have hj := j.isLt; simp at hj), hBZ₀.trans hCZ₀.symm⟩
      have hm₀ : 0 < m := Nat.pos_of_ne_zero hm
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hPrev (j : ℕ) (hj : j < m) := (ih j hj (hj.trans hmM)).1
      have hZ : AgreeBelow m B.Z C.Z := fun j hj ↦ (ih j hj (hj.trans hmM)).2
      have hR : AgreeBelow m B.R C.R := ChartMap.normal_agree_of_base hu hZ (hBR₀.trans hCR₀.symm)
        eBZ eCZ hBZbase hBJ hCJ
      obtain ⟨ss, hs⟩ := exists_isSlopeList d μ m
      have hST : AgreeBelow m S.Z T.Z :=
        ((standardChart_agree h hs).1.mono (Nat.le_succ m)).trans
          ((poleStandardStep_agree hPrev ss 0 Series.base).trans
            ((standardChart_agree k hs).1.mono (Nat.le_succ m)).symm)
      let Δ (z : ℂ) := coeff m B.Z z - coeff m C.Z z
      let W := wallDegree (h-k) m ss
      have hEq (z : ℂ) : Δ (z+d.τ) * (coeff 0 G.R z)^m =
          (m : ℂ) / kappa * W z * (c z)^m + Δ z := by
        have h1 := G.act_difference_top eBZ eCZ hZ z
        have h2 := B.act_difference_top eSZ eTZ hST z
        have h3 := ChartMap.act_difference_chart_top hm₀ hZ hR (F := T.Z) z
        rw [hGZ, hBaseB m hmM, hBaseC m hmM] at h1
        rw [hBZ₀, id_eq, hBR₀, standardChart_wall_update hm₀ hPrev hs] at h2
        have hd (w : ℂ) : deriv (coeff 0 T.Z) w = 1 := by
          rw [hTZ₀]
          have he : HasDerivAt (fun t : ℂ ↦ t + d.τ) 1 w := (hasDerivAt_id w).add_const _
          exact he.deriv
        rw [hd, one_mul] at h3
        dsimp only [Δ,W]
        linear_combination -h1 + h2 + h3
      let Q (z : ℂ) := -(kappa / m) * (Δ z / (c z)^m)
      have eQ : Differentiable ℂ Q := by
        intro z
        have ec : AnalyticAt ℂ c z := hBR₀ ▸ eBR 0 z
        exact (analyticAt_const.mul (((eBZ m z).sub (eCZ m z)).div (ec.pow m)
          (pow_ne_zero m (cNZ z)))).differentiableAt
      have pQ : Function.Periodic Q 1 := by
        have pc : Function.Periodic c 1 := hBR₀ ▸ pBR 0
        intro z
        have h1 := pBZ m z
        have h2 := pCZ m z
        simp only [map_sub, Pi.sub_apply] at h1 h2
        have hd : Δ (z+1) = Δ z := by dsimp [Δ]; linear_combination h1 - h2
        simp only [Q, hd, pc z]
      have hW : W = wallDegree (Pi.single m (h m - k m)) m ss :=
        wallDegree_sameRow (by simp [Pi.sub_apply]) ss
      have hcQ (z : ℂ) : Q z * (c z)^m = -(kappa / m) * Δ z := by
        dsimp only [Q]
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero m (cNZ z))]
      have hCob (z : ℂ) : 0 + Q z - d.factor (0,1) z ^ m * Q (z+d.τ) = W z := by
        rw [zero_add]
        apply mul_right_cancel₀ (pow_ne_zero m (cNZ z))
        have hM : d.factor (0,1) z ^ m * (c z)^m = (coeff 0 G.R z)^m * (c (z+d.τ))^m := by
          rw [← mul_pow, ← mul_pow, hMark z]
        have hκ : kappa / (m : ℂ) * (m / kappa) = 1 := by field_simp [kappa_nonzero, hmC]
        rw [sub_mul, hcQ z, show d.factor (0,1) z ^ m * Q (z+d.τ) * (c z)^m =
          (d.factor (0,1) z ^ m * (c z)^m) * Q (z+d.τ) by ring, hM, mul_assoc,
          mul_comm (c (z+d.τ)^m), hcQ (z+d.τ)]
        calc
          _ = (kappa / (m : ℂ)) * (Δ (z+d.τ) * (coeff 0 G.R z)^m - Δ z) := by ring
          _ = _ := by rw [hEq, add_sub_cancel_right, ← mul_assoc, ← mul_assoc, hκ, one_mul]
      obtain ⟨q, _, huniq⟩ := wall_degree_split (R := 0) hm₀ hs (differentiable_const _) (fun _ ↦ rfl)
      have hPair : (h m - k m, Q) = q := huniq _ ⟨eQ, pQ, fun z ↦ (hCob z).trans (congrFun hW z)⟩
      have hZero : ((0 : Fin (d.n*m) → ℂ), (0 : ℂ → ℂ)) = q := huniq _
        ⟨differentiable_const _, fun _ ↦ rfl, fun z ↦ by
          have hs0 : Pi.single m (0 : Fin (d.n*m) → ℂ) = (0 : Walls d) := by simp
          rw [hs0, wallDegree_zero]
          simp⟩
      have he := hPair.trans hZero.symm
      refine ⟨sub_eq_zero.mp (congrArg Prod.fst he), funext fun z ↦ ?_⟩
      have hQz : Q z = 0 := congrFun (congrArg Prod.snd he) z
      have hd := hcQ z
      rw [hQz, zero_mul] at hd
      have hNZ : -(kappa / (m : ℂ)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero kappa_nonzero hmC)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hNZ)
  have hZ : AgreeBelow M B.Z C.Z := fun j hj ↦ (both j hj).2
  exact ⟨fun j hj ↦ (both j hj).1, hZ,
    ChartMap.normal_agree_of_base hu hZ (hBR₀.trans hCR₀.symm) eBZ eCZ hBZbase hBJ hCJ⟩

theorem Normalizes.wallStage {h : Walls d} {B : ChartMap} {M : ℕ}
    (hB : Normalizes G u c h μ B) : WallStage G u c h μ M B := by
  have he := hB.base_equation
  obtain ⟨eBZ, eBR, pBZ, pBR, hBZ₀, hBR₀, hBJ, _⟩ := hB
  exact ⟨eBZ, eBR, pBZ, pBR, hBZ₀, hBR₀, hBJ, fun j _ ↦ congrArg (coeff j) he⟩

/-- Two marked normal forms for the same normalized volume and cut have the same wall sequence and
chart. -/
theorem normalizes_unique {h k : Walls d} {B C : ChartMap} (hu : coeff 0 u = 1)
    (hGZ : coeff 0 G.Z = fun z ↦ z + d.τ)
    (hMark : ∀ z, coeff 0 G.R z * c (z+d.τ) = d.factor (0,1) z * c z)
    (cNZ : ∀ z, c z ≠ 0) (hB : Normalizes G u c h μ B) (hC : Normalizes G u c k μ C) :
    h = k ∧ B = C := by
  have h (m : ℕ) := WallStage.unique hu hGZ hMark cNZ (hB.wallStage (M := m+1)) hC.wallStage
  refine ⟨funext fun m ↦ (h m).1 m (Nat.lt_succ_self m), ?_⟩
  have hZ : B.Z = C.Z := PowerSeries.ext fun m ↦ (h m).2.1 m (Nat.lt_succ_self m)
  have hR : B.R = C.R := PowerSeries.ext fun m ↦ (h m).2.2 m (Nat.lt_succ_self m)
  cases B
  cases C
  cases hZ
  cases hR
  rfl

end FormalNeighborhoods