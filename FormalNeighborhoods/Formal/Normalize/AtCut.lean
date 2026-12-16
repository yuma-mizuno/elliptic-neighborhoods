module

public import FormalNeighborhoods.Formal.Wall.Stage
public import FormalNeighborhoods.Formal.Adapted

/-!
# Marked normalization at a chosen slope cut

A marked chart with normalized invariant volume admits a wall sequence and a normalizing chart at any real slope cut.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm CategoryTheory

private structure Approximation {d : Data} (G : ChartMap) (u : Series) (c : ℂ → ℂ) (μ : ℝ) (n : ℕ) where
  walls : Walls d
  chart : ChartMap
  valid : WallStage G u c walls μ (n+1) chart

private theorem standardChart_walls_agree {d : Data} {h k : Walls d} (μ : ℝ) {m : ℕ}
    (hm : ∀ j < m+1, h j = k j) :
    AgreeBelow (m+1) (standardChart h μ).Z (standardChart k μ).Z := by
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ m
  exact (standardChart_agree h hs).1.trans
    ((poleStandardStep_agree hm ss 0 Series.base).trans (standardChart_agree k hs).1.symm)

/-- The volume-adapted coordinates give the first stage of wall normalization.
At this order only the translation on the boundary enters the conjugacy equation. -/
theorem adaptedChart_wallStage {d : Data} {G : ChartMap} {u : Series} {c : ℂ → ℂ}
    (hg₀ : coeff 0 G.Z = fun z ↦ z + d.τ)
    (eu : Entire u) (pu : PeriodicSeries u) (h₀ : coeff 0 u = 1)
    (ec : Differentiable ℂ c) (pc : Function.Periodic c 1) (μ : ℝ) :
    WallStage (d := d) G u c 0 μ 1 (adaptedChart u c) := by
  obtain ⟨ez, er, pz, pr⟩ := adaptedChart_regular eu pu ec pc
  obtain ⟨hz, hr⟩ := adaptedChart_leading u c
  refine ⟨ez, er, pz, pr, hz, hr, adaptedChart_logJac u c h₀, ?_⟩
  intro j hj
  rw [Nat.lt_one_iff.mp hj]
  funext z
  simp only [ChartMap.act, Series.coeff_zero_pull, hz,
    (standardChart_leading (0 : Walls d) μ).1, hg₀, id_eq]

/-- The formal recursion only needs the second generator and its marking. -/
theorem ChartMap.normalizes_at_cut {d : Data} {G : ChartMap} {c : ℂ → ℂ}
    (hg : Entire G.Z ∧ Entire G.R ∧ PeriodicSeries (G.Z - Series.base) ∧ PeriodicSeries G.R)
    (hg₀ : coeff 0 G.Z = fun z ↦ z + d.τ)
    (hc : Differentiable ℂ c ∧ Function.Periodic c 1 ∧ (∀ z, c z ≠ 0) ∧
      ∀ z, coeff 0 G.R z * c (z + d.τ) = d.factor (0,1) z * c z)
    {u : Series} (hu : G.IsVolume u) (h₀ : coeff 0 u = 1) (μ : ℝ) :
    ∃ (h : Walls d) (B : ChartMap), Normalizes G u c h μ B := by
  classical
  have hMark := hc.2.2.2
  have hB₀ := adaptedChart_wallStage (d := d) hg₀ hu.1 hu.2.1 h₀ hc.1 hc.2.1 μ
  let extend (n : ℕ) (s : Approximation (d := d) G u c μ n) :
      {p : (Fin (d.n*(n+1)) → ℂ) × ChartMap //
        WallStage G u c (s.walls + Pi.single (n+1) p.1) μ (n+2) p.2 ∧
          AgreeBelow (n+1) p.2.Z s.chart.Z ∧ AgreeBelow (n+1) p.2.R s.chart.R} := Classical.choice (by
    obtain ⟨r, B', hB', hZ, hR⟩ := s.valid.next (Nat.zero_lt_succ n) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
      hg₀ hMark hc.2.2.1
    exact ⟨⟨⟨r, B'⟩, hB', hZ, hR⟩⟩)
  let s : ∀ n, Approximation (d := d) G u c μ n := Nat.rec ⟨0, adaptedChart u c, hB₀⟩ fun n s ↦
    ⟨s.walls + Pi.single (n+1) (extend n s).val.1, (extend n s).val.2, (extend n s).property.1⟩
  let h : Walls d := fun j ↦ (s j).walls j
  let Z := assemble fun n ↦ (s n).chart.Z
  let R := assemble fun n ↦ (s n).chart.R
  let B : ChartMap := ⟨Z, R⟩
  have hStability (j n : ℕ) (hj : j ≤ n) : (s n).walls j = h j := by
    induction n with
    | zero => rw [show j = 0 by omega]
    | succ n ih =>
      by_cases he : j = n+1
      · subst j; rfl
      · have heq : (s (n+1)).walls = (s n).walls + Pi.single (n+1) (extend n (s n)).val.1 := rfl
        rw [heq, Pi.add_apply, Pi.single_eq_of_ne he, add_zero, ih (by omega)]
  have hZNext (n : ℕ) : AgreeBelow (n+1) (s (n+1)).chart.Z (s n).chart.Z := (extend n (s n)).property.2.1
  have hRNext (n : ℕ) : AgreeBelow (n+1) (s (n+1)).chart.R (s n).chart.R := (extend n (s n)).property.2.2
  have hZ (n : ℕ) : AgreeBelow (n+1) B.Z (s n).chart.Z := by
    exact (assemble_spec (fun i ↦ (s i).chart.Z)
      (fun j ↦ (hZNext j).mono (Nat.le_succ j)) (n+1)).trans (hZNext n)
  have hR (n : ℕ) : AgreeBelow (n+1) B.R (s n).chart.R := by
    exact (assemble_spec (fun i ↦ (s i).chart.R)
      (fun j ↦ (hRNext j).mono (Nat.le_succ j)) (n+1)).trans (hRNext n)
  have eBZ : Entire B.Z := fun j z ↦ by
    rw [hZ j j (Nat.lt_succ_self j)]
    exact (s j).valid.entireZ j z
  have eBR : Entire B.R := fun j z ↦ by
    rw [hR j j (Nat.lt_succ_self j)]
    exact (s j).valid.entireR j z
  have pBZ : PeriodicSeries (B.Z - Series.base) := fun j z ↦ by
    simp only [map_sub, Pi.sub_apply, hZ j j (Nat.lt_succ_self j)]
    exact (s j).valid.periodicZ j z
  have pBR : PeriodicSeries B.R := fun j z ↦ by
    rw [hR j j (Nat.lt_succ_self j)]
    exact (s j).valid.periodicR j z
  have hBZ₀ : coeff 0 B.Z = id := (hZ 0 0 Nat.zero_lt_one).trans (s 0).valid.leadingZ
  have hBR₀ : coeff 0 B.R = c := (hR 0 0 Nat.zero_lt_one).trans (s 0).valid.leadingR
  have hVolB : B.logJac = u * B.R := by
    apply PowerSeries.ext
    intro j
    rw [ChartMap.logJac_agree (hZ j) (hR j) j (Nat.lt_succ_self j), (s j).valid.volume,
      ((AgreeBelow.refl (j+1) u).mul (hR j)) j (Nat.lt_succ_self j)]
  let S := standardChart h μ
  have hConjZ : G.act B.Z = B.act S.Z := by
    apply PowerSeries.ext
    intro j
    let m := j+1
    have hS : AgreeBelow m S.Z (standardChart (s j).walls μ).Z :=
      standardChart_walls_agree μ fun i hi ↦ (hStability i j (Nat.lt_succ_iff.mp hi)).symm
    rw [G.act_agree (hZ j) j (Nat.lt_succ_self j), (s j).valid.base_agree j (Nat.lt_succ_self j),
      B.act_agree hS j (Nat.lt_succ_self j), ChartMap.act_agree_chart (hZ j) (hR j) _ j (Nat.lt_succ_self j)]
  have hWallStage (m : ℕ) : WallStage G u c h μ m B :=
    ⟨eBZ, eBR, pBZ, pBR, hBZ₀, hBR₀, hVolB, fun j _ ↦ congrArg (coeff j) hConjZ⟩
  have hConjR : (G.compose B).R = (B.compose S).R := by
    apply PowerSeries.ext
    intro j
    exact ((hWallStage (j+1)).geometry hg.1 hg.2.1 hg₀ hMark h₀ hu) j (Nat.lt_succ_self j)
  have hS := standardChart_regular h μ
  have hConjX : G.act (X * B.R) = B.act (X * S.R) := by
    rw [← B.act_transverse, ← ChartMap.compose_act eBZ eBR Entire.X,
      (G.compose B).act_transverse, hConjR, ← (B.compose S).act_transverse,
      ChartMap.compose_act hS.1 hS.2.1 Entire.X, S.act_transverse]
  refine ⟨h, B, eBZ, eBR, pBZ, pBR, hBZ₀, hBR₀, hVolB, fun M ss hs ↦ ?_⟩
  obtain ⟨hZS, hRS⟩ := standardChart_agree h hs
  constructor
  · rw [hConjZ]
    exact PowerSeries.jet_eq_jet_iff.mpr (B.act_agree hZS)
  · rw [hConjX, ← finiteStandardChart_transverse]
    exact PowerSeries.jet_eq_jet_iff.mpr (B.act_agree (AgreeBelow.x_mul_series hRS))

theorem Cylinder.IsMarking.normalizes_at_cut {d : Data} {Y : ℕ ⥤ TauCeti.ComplexAnalyticSpace}
    {P : Cylinder d Y} {c : ℂ → ℂ} (hc : P.IsMarking c)
    {u : Series} (hu : P.G.IsVolume u) (h₀ : coeff 0 u = 1) (μ : ℝ) :
    ∃ (h : Walls d) (B : ChartMap), Normalizes P.G u c h μ B :=
  ChartMap.normalizes_at_cut P.regular P.leading.1 hc hu h₀ μ

end FormalNeighborhoods
