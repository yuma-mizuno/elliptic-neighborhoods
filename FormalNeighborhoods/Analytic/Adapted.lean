module

public import FormalNeighborhoods.Analytic.Inverse
public import FormalNeighborhoods.Formal.Adapted

/-! # Volume-adapted automorphisms of the formal plane

The Euler equation fixes each coefficient of R. A nowhere-vanishing
constant coefficient makes (z, v) ↦ (z, vR) invertible on the tower.
-/

public section
noncomputable section
namespace FormalNeighborhoods
open CategoryTheory PowerSeries

/-- A periodic normalized log volume density and a nowhere-zero periodic
normal frame determine a unique fixed-base automorphism. The equation
v ∂ᵥR = (u − 1)R expresses the pullback of the standard log volume. -/
theorem existsUnique_adaptedIso {u : Series} {c : ℂ → ℂ}
    (eu : Entire u) (pu : PeriodicSeries u) (h₀ : coeff 0 u = 1)
    (ec : Differentiable ℂ c) (pc : Function.Periodic c 1) (hc : ∀ z, c z ≠ 0) :
    ∃! L : formalPlane ≅ formalPlane, ∃ R : Series,
      coeff 0 R = c ∧ PeriodicSeries R ∧ euler R = (u - 1) * R ∧
      HasCoordinates L.hom Series.base (X * R) := by
  let B := adaptedChart u c
  obtain ⟨ez, er, _, pr⟩ := adaptedChart_regular eu pu ec pc
  obtain ⟨hz, hr⟩ := adaptedChart_leading u c
  have hJac := adaptedChart_logJac u c h₀
  obtain ⟨L, hL⟩ := ChartMap.exists_axisIso ez er hz (by rw [hr]; exact hc)
  refine ⟨L, ⟨B.R, hr, pr, (ChartMap.logJac_base_iff u B.R).mp hJac, hL⟩, ?_⟩
  rintro K ⟨R, hR, _, hE, hK⟩
  have hB : ChartMap.mk Series.base R = B :=
    (existsUnique_adaptedChart h₀ c).unique
      ⟨rfl, hR, (ChartMap.logJac_base_iff u R).mpr hE⟩ ⟨rfl, hr, hJac⟩
  have he : R = B.R := congrArg ChartMap.R hB
  rw [he] at hK
  exact Iso.ext (hK.unique hL)

/-- On a marked cylinder it suffices to assume that some invariant log volume
exists. Its normalization and the resulting fixed-base coordinates are unique. -/
theorem Cylinder.IsMarking.existsUnique_adaptedIso {d : Data}
    {Y : ℕ ⥤ TauCeti.ComplexAnalyticSpace} {P : Cylinder d Y} {c : ℂ → ℂ}
    (hc : P.IsMarking c) (hvol : ∃ v, P.G.IsVolume v) :
    ∃! L : formalPlane ≅ formalPlane, ∃ u R : Series,
      P.G.IsVolume u ∧ coeff 0 u = 1 ∧ coeff 0 R = c ∧ PeriodicSeries R ∧
      euler R = (u - 1) * R ∧ HasCoordinates L.hom Series.base (X * R) := by
  obtain ⟨u, hU⟩ := hc.existsUnique_normalized_volume hvol
  obtain ⟨hu, h₀⟩ := (hU u).mpr rfl
  obtain ⟨L, ⟨R, hR⟩, hL⟩ :=
    FormalNeighborhoods.existsUnique_adaptedIso hu.1 hu.2.1 h₀ hc.1 hc.2.1 hc.2.2.1
  refine ⟨L, ⟨u, R, hu, h₀, hR⟩, ?_⟩
  rintro K ⟨v, S, hv, hv₀, hS⟩
  rw [(hU v).mp ⟨hv, hv₀⟩] at hS
  exact hL K ⟨S, hS⟩

end FormalNeighborhoods
