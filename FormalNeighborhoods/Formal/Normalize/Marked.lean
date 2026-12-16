module

public import FormalNeighborhoods.Formal.Normalize.Unique
public import FormalNeighborhoods.Formal.Chart.Cut

/-!
# Normal form in a marked cylinder

A normalized volume and a boundary marking determine a formal chart with the standard wall action. The theorem characterizes the wall rows and the normalizing chart together.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm CategoryTheory

variable {d : Data} {Y : ℕ ⥤ TauCeti.ComplexAnalyticSpace}

theorem ChartMap.ext_coords {A B : ChartMap} (hZ : A.Z = B.Z) (hR : A.R = B.R) : A = B := by
  cases A; cases B; cases hZ; cases hR; rfl

private theorem Cylinder.IsMarking.composition_eq {P : Cylinder d Y} {c : ℂ → ℂ}
    (hc : P.IsMarking c) {u : Series} (eU : P.G.IsVolume u) (hU₀ : coeff 0 u = 1)
    {h : Walls d} {μ : ℝ} {B : ChartMap}
    (eBZ : Entire B.Z) (eBR : Entire B.R) (pBZ : PeriodicSeries (B.Z - Series.base))
    (pBR : PeriodicSeries B.R) (hBZ : coeff 0 B.Z = id) (hBR : coeff 0 B.R = c)
    (hBlog : B.logJac = u * B.R) (hBase : P.G.act B.Z = B.act (standardChart h μ).Z) :
    P.G.compose B = B.compose (standardChart h μ) := by
  apply ChartMap.ext_coords hBase
  apply PowerSeries.ext
  intro j
  have hStage : WallStage P.G u c h μ (j+1) B :=
    ⟨eBZ, eBR, pBZ, pBR, hBZ, hBR, hBlog, fun i _ ↦ congrArg (coeff i) hBase⟩
  exact (hStage.geometry P.regular.1 P.regular.2.1 P.leading.1 hc.2.2.2 hU₀ eU) j (Nat.lt_succ_self j)

theorem Cylinder.IsMarking.normalizes_of_composition {P : Cylinder d Y} {c : ℂ → ℂ}
    {u : Series} {h : Walls d} {μ : ℝ} {B : ChartMap}
    (eBZ : Entire B.Z) (eBR : Entire B.R) (pBZ : PeriodicSeries (B.Z - Series.base))
    (pBR : PeriodicSeries B.R) (hBZ : coeff 0 B.Z = id) (hBR : coeff 0 B.R = c)
    (hBlog : B.logJac = u * B.R) (hEq : P.G.compose B = B.compose (standardChart h μ)) :
    Normalizes P.G u c h μ B := by
  let S := standardChart h μ
  have hS := standardChart_regular h μ
  have hZ : P.G.act B.Z = B.act S.Z := congrArg ChartMap.Z hEq
  have hX : P.G.act (X * B.R) = B.act (X * S.R) := by
    rw [← B.act_transverse, ← ChartMap.compose_act eBZ eBR Entire.X, hEq,
      ChartMap.compose_act hS.1 hS.2.1 Entire.X, S.act_transverse]
  refine ⟨eBZ, eBR, pBZ, pBR, hBZ, hBR, hBlog, fun M ss hs ↦ ?_⟩
  obtain ⟨hZS,hRS⟩ := standardChart_agree h hs
  constructor
  · rw [hZ]
    exact PowerSeries.jet_eq_jet_iff.mpr (B.act_agree hZS)
  · rw [hX, ← finiteStandardChart_transverse]
    exact PowerSeries.jet_eq_jet_iff.mpr (B.act_agree (AgreeBelow.x_mul_series hRS))

private theorem Cylinder.IsMarking.normalizes_move_step {P : Cylinder d Y} {c : ℂ → ℂ}
    (hc : P.IsMarking c) {u : Series} (hu : P.G.IsVolume u) (hU₀ : coeff 0 u = 1)
    {h : Walls d} {μ ν : ℝ} (hμν : μ ≤ ν) (hν : ν ≤ μ + d.n) {B : ChartMap}
    (hB : Normalizes P.G u c h μ B) : Normalizes P.G u c h ν (B.compose (cutChart h μ ν)) := by
  have hBase := hB.base_equation
  obtain ⟨eBZ, eBR, pBZ, pBR, hBZ, hBR, hBlog, _⟩ := hB
  let C := cutChart h μ ν
  let B' := B.compose C
  let S := standardChart h μ
  let T := standardChart h ν
  have eC := cutChart_regular h μ ν
  have eS := standardChart_regular h μ
  have eT := standardChart_regular h ν
  have hC := cutChart_leading h μ ν
  have eB'Z : Entire B'.Z := B.act_entire eBZ eBR eC.1
  have eB'R : Entire B'.R := eBR.mul (B.act_entire eBZ eBR eC.2.1)
  have hG := hc.composition_eq hu hU₀ eBZ eBR pBZ pBR hBZ hBR hBlog hBase
  have ht (F : Series) (eF : Entire F) : (P.G.compose B').act F = (B'.compose T).act F := by
    have eCF : Entire (C.act F) := C.act_entire eC.1 eC.2.1 eF
    have eTF : Entire (T.act F) := T.act_entire eT.1 eT.2.1 eF
    calc
      _ = P.G.act (B.act (C.act F)) := by
        rw [ChartMap.compose_act eB'Z eB'R eF, ChartMap.compose_act eC.1 eC.2.1 eF]
      _ = (P.G.compose B).act (C.act F) := (ChartMap.compose_act eBZ eBR eCF).symm
      _ = (B.compose S).act (C.act F) := by rw [hG]
      _ = B.act (S.act (C.act F)) := ChartMap.compose_act eS.1 eS.2.1 eCF
      _ = B.act (C.act (T.act F)) := by rw [cutChart_intertwines h hμν hν eF]
      _ = B'.act (T.act F) := (ChartMap.compose_act eC.1 eC.2.1 eTF).symm
      _ = _ := (ChartMap.compose_act eT.1 eT.2.1 eF).symm
  have hEq : P.G.compose B' = B'.compose T := by
    have hZ := ht Series.base Entire.base
    have hR := ht X Entire.X
    rw [ChartMap.act_base, ChartMap.act_base] at hZ
    rw [ChartMap.act_transverse, ChartMap.act_transverse] at hR
    apply ChartMap.ext_coords hZ
    apply PowerSeries.ext
    intro j
    simpa only [coeff_succ_X_mul] using congrArg (coeff (j+1)) hR
  have hP := ChartMap.compose_periodic eC.1 pBZ pBR eC.2.2.1 eC.2.2.2
  have hB'Z : coeff 0 B'.Z = id := by
    funext z
    change coeff 0 (B.act C.Z) z = z
    rw [ChartMap.act, Series.coeff_zero_pull, hC.1, hBZ]
    rfl
  have hB'R : coeff 0 B'.R = c := by
    have he (F H : Series) : coeff 0 (F * H) = coeff 0 F * coeff 0 H := by simp
    funext z
    change coeff 0 (B.R * B.act C.R) z = c z
    rw [he, Pi.mul_apply, ChartMap.act, Series.coeff_zero_pull, hC.2, Pi.one_apply, mul_one, hBR]
  exact Cylinder.IsMarking.normalizes_of_composition eB'Z eB'R hP.1 hP.2 hB'Z hB'R
    (B.compose_carriesVolume eBZ eBR eC.1 eC.2.1 hBlog (cutChart_logJac h μ ν)) hEq

theorem Cylinder.IsMarking.normalizes_move {P : Cylinder d Y} {c : ℂ → ℂ}
    (hc : P.IsMarking c) {u : Series} (hu : P.G.IsVolume u) (hU₀ : coeff 0 u = 1)
    {h : Walls d} {μ ν : ℝ} (hμν : μ ≤ ν) {B : ChartMap} (hB : Normalizes P.G u c h μ B) :
    ∃ B', Normalizes P.G u c h ν B' := by
  have hn : (0 : ℝ) < d.n := by exact_mod_cast d.hn
  obtain ⟨N, hN⟩ := exists_nat_ge ((ν-μ) / (d.n : ℝ))
  have hBound : ν ≤ μ + N * d.n := by linarith [(div_le_iff₀ hn).mp hN]
  clear hN
  induction N generalizing μ B with
  | zero =>
    have h : ν = μ := le_antisymm (by simpa using hBound) hμν
    exact ⟨B, h.symm ▸ hB⟩
  | succ N ih =>
    by_cases hShort : ν ≤ μ + d.n
    · exact ⟨B.compose (cutChart h μ ν), hc.normalizes_move_step hu hU₀ hμν hShort hB⟩
    · let r := μ + (d.n : ℝ)
      have hBr := hc.normalizes_move_step hu hU₀ (by dsimp [r]; linarith : μ ≤ r) (le_rfl : r ≤ μ + d.n) hB
      exact ih (by dsimp [r]; linarith) hBr (by dsimp [r]; push_cast at hBound; linarith)

/-- A marked cylinder with an invariant volume has a unique normalized volume and a single wall
sequence admitting a unique normalizing chart at each cut. -/
theorem marked_normal_form (P : Cylinder d Y) {c : ℂ → ℂ} (hc : P.IsMarking c)
    (hvol : ∃ v, P.G.IsVolume v) :
    ∃ u, (∀ v, P.G.IsVolume v ∧ PowerSeries.coeff 0 v = 1 ↔ v = u) ∧
      ∃ h : Walls d, ∀ μ : ℝ, (∃! B, Normalizes P.G u c h μ B) ∧
        ∀ k B, Normalizes P.G u c k μ B → k = h := by
  obtain ⟨u, hU⟩ := hc.existsUnique_normalized_volume hvol
  obtain ⟨hu, hU₀⟩ := (hU u).mpr rfl
  obtain ⟨h, B, hB⟩ := hc.normalizes_at_cut hu hU₀ 0
  refine ⟨u, hU, h, fun μ ↦ ?_⟩
  have hx : ∃ B', Normalizes P.G u c h μ B' := by
    let c₀ : ℝ := min 0 μ
    obtain ⟨k, A, hA⟩ := hc.normalizes_at_cut hu hU₀ c₀
    obtain ⟨A₀, hA₀⟩ := hc.normalizes_move hu hU₀ (min_le_left 0 μ) hA
    have he := (normalizes_unique hU₀ P.leading.1 hc.2.2.2 hc.2.2.1 hA₀ hB).1
    exact he ▸ hc.normalizes_move hu hU₀ (min_le_right 0 μ) hA
  obtain ⟨B', hB'⟩ := hx
  exact ⟨⟨B', hB', fun A hA ↦ (normalizes_unique hU₀ P.leading.1 hc.2.2.2 hc.2.2.1 hA hB').2⟩,
    fun k A hA ↦ (normalizes_unique hU₀ P.leading.1 hc.2.2.2 hc.2.2.1 hA hB').1⟩

end FormalNeighborhoods
