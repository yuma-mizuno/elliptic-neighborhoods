module

public import EllipticNeighborhoods.Projection.HarmonicLinear
public import EllipticNeighborhoods.Projection.StandardLinear
public import EllipticNeighborhoods.HarmonicCoordinatesTheorem

/-! Compatibility of the standard and harmonic expansions under transport. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {h : Walls d} {A : Global d}
  {μ : ℝ} {m : ℕ} {a : Am g.S m} {F G : Series} {B : g.Chart → ChartMap}

/-- Transporting the cleared standard expansion gives the cleared harmonic
expansion multiplied by the transverse normalizing unit to the pole order. -/
theorem HarmonicStandardData.compare_expansion (s : HarmonicStandardData A h μ)
    (localStd : LocalStandard g Ω h μ B) (harmonic : nabla d (readGlobal A) = 0)
    (hΩ : Normalized g Ω) (hF : StandardExpansion g Ω h μ a F)
    (hG : HarmonicExpansion g (s.toChartData localStd harmonic).candidate a G) :
    (tail s.T)^m * G = pull s.Z s.T (onLog F) := by
  let c := s.toChartData localStd harmonic
  let p := c.candidate
  apply PowerSeries.ext
  intro j
  funext z
  obtain ⟨i,hi⟩ := patch_cover g.S z
  obtain ⟨f,hf,hdata⟩ := a.property
  obtain ⟨u,hu⟩ := hdata i
  obtain ⟨U,hU,-⟩ := represents_existsUnique i hu.1
  let E := Series.evaluate z
  let Z := c.Z i
  let T := c.T i
  let P := pullHom Z T z (c.normal_zero i z hi)
  have heF := hF.chart_eq hΩ localStd i (⟨f,hf,hu⟩ : Numerator i a u)
  have heG := hG.chart_eq i (⟨f,hf,hu⟩ : Numerator i a u) hU
  have hUlocal := c.readRepresentatives i U (jet u) (i.readChart_rep hu.1 hU)
  have hTlocal : sameOn i.U (p.T i) T := by
    have hh := c.readRepresentatives i i.fiberSection X (i.readChart_normal i.fiberRep)
    intro w hw k
    exact (hh w hw k).trans (pull_X_at (c.normal_zero i w hw) k)
  have hRlocal : sameAt z (p.R i) (tail T) := by
    intro k
    rw [Candidate.coeff_R, coeff_tail]
    exact hTlocal z hi (k+1)
  let r : coeffsAnalytic (coeff 0 Z z) :=
    ⟨(B i).R, by rw [c.base i z hi]; exact localStd.1.analytic_R i hi⟩
  let u' : coeffsAnalytic (coeff 0 Z z) :=
    ⟨jet u, by rw [c.base i z hi]; exact jet_analytic (hu.1 _ ⟨hi,rfl⟩)⟩
  let x : coeffsAnalytic (coeff 0 Z z) := ⟨X, fun k ↦ entire_X k _⟩
  have ht : E (pull Z T ((B i).act X)) = E s.T := by
    have hh := evaluate_eq_iff.mpr (s.chart_pull localStd.1 i hi (fun k ↦ entire_X k z))
    exact hh.trans (evaluate_eq_iff.mpr (pull_X_at (by rw [s.normal_zero]; rfl)))
  have ht' : P (x*r) = E s.T := by
    rw [← ht, ChartMap.act_X]
    rfl
  have hX : P x = E T := evaluate_eq_iff.mpr (pull_X_at (c.normal_zero i z hi))
  have hlocTail : E T = E X * E (tail T) := by
    have hn : coeff 0 T =ᶠ[𝓝 z] 0 :=
      (i.U.isOpen.eventually_mem hi).mono fun w hw ↦ c.normal_zero i w hw
    change evaluate z T = _
    rw [(near_tail hn).evaluate, map_mul]
  have hstdTail : E s.T = E X * E (tail s.T) := by
    have hn : coeff 0 s.T =ᶠ[𝓝 z] 0 := by rw [s.normal_zero]
    change evaluate z s.T = _
    rw [(near_tail hn).evaluate, map_mul]
  have hR : E (tail s.T) = E (p.R i) * P r := by
    rw [map_mul, hX, hlocTail, hstdTail, mul_assoc] at ht'
    exact (mul_left_cancel₀ (evaluate_X_ne_zero z) ht').symm.trans
      (congrArg (· * P r) (evaluate_eq_iff.mpr hRlocal).symm)
  have hM : E (pull s.Z s.T (onLog F)) = P (r^m * u') := by
    have hh := evaluate_eq_iff.mpr (s.chart_pull localStd.1 i hi (fun k ↦ entire_onLog hF.1 k z))
    refine hh.symm.trans ?_
    apply Near.pull (Z := Z)
    intro k
    change coeff k ((B i).act (onLog F)) =ᶠ[𝓝 (coeff 0 Z z)] coeff k ((B i).R^m * jet u)
    rw [c.base i z hi]
    exact (i.U.isOpen.eventually_mem hi).mono fun w hw ↦ heF w hw k
  have hnum : E (p.R i) ^ m * E G = P u' := by
    rw [← map_pow, ← map_mul]
    exact (evaluate_eq_iff.mpr (heG z hi)).trans (evaluate_eq_iff.mpr (hUlocal z hi))
  have heq : E ((tail s.T)^m * G) = E (pull s.Z s.T (onLog F)) := by
    rw [map_mul, map_pow, hR, hM, map_mul, map_pow, mul_pow, ← hnum]
    ac_rfl
  exact evaluate_eq_iff.mp heq j

theorem strictTransport_expansion {b : ℝ} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (hb : Irrational b)
    (s : HarmonicStandardData A h (-b*d.n))
    (hZ : s.Z = strictTransport hH hb entireBase) (hT : s.T = strictTransport hH hb entireNormal)
    (localStd : LocalStandard g Ω h (-b*d.n) B) (harmonic : nabla d (readGlobal A) = 0)
    (hΩ : Normalized g Ω) (hF : StandardExpansion g Ω h (-b*d.n) a F)
    (hG : HarmonicExpansion g (s.toChartData localStd harmonic).candidate a G) :
    (tail (strictTransport hH hb entireNormal))^m * G =
      strictTransport hH hb ⟨onLog F, entire_onLog hF.1⟩ := by
  rw [strictTransport_pull hH hb ⟨onLog F, entire_onLog hF.1⟩, ← hZ, ← hT]
  exact s.compare_expansion localStd harmonic hΩ hF hG

/-- The canonical harmonic and standard expansions of a pole germ are related by
the transport of the normalized global transverse coordinate. -/
theorem strictTransport_canonicalExpansion {p : Candidate g}
    (hΩ : Normalized g Ω) (hp : IsHarmonic g Ω p)
    (hh : NormalWalls g Ω h) (ha : HasFormula (readGlobal p.A) h)
    {b : ℝ} (hb : Irrational b) (a : Am g.S m) :
    (tail (strictTransport (completion_spec h) hb entireNormal))^m *
        harmonicSeries hp ha m a =
      strictTransport (completion_spec h) hb
        ⟨onLog (standardSeries hΩ hh m (-b*d.n) a),
          entire_onLog (standardSeries_spec hΩ hh (-b*d.n) a).1⟩ := by
  obtain ⟨B,hB⟩ := (hh (-b*d.n)).1
  have he := harmonicCoordinates_full.formula hΩ hp ⟨B,hB⟩ (completion_spec h)
  let s := transportedData (completion_spec h) hb he
  let c := s.toChartData hB hp.harmonic
  have hcp : c.candidate = p :=
    (harmonicCoordinates_full.coordinates g hΩ).unique (c.isHarmonic hp.positive hp.harmonic) hp
  have hG : HarmonicExpansion g c.candidate a (harmonicSeries hp ha m a) := by
    rw [hcp]
    exact harmonicSeries_spec hp ha a
  exact strictTransport_expansion (completion_spec h) hb s rfl rfl hB hp.harmonic hΩ
    (standardSeries_spec hΩ hh (-b*d.n) a) hG

end EllipticNeighborhoods
