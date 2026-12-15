module

public import EllipticNeighborhoods.HarmonicCoordinatesTheorem
public import EllipticNeighborhoods.Hamilton.ZeroTransport

/-! The harmonic coordinates of a zero-wall germ are its ordinary holomorphic coordinates. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series TopologicalSpace
open scoped Topology ComplexConjugate

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S}
  {p : Candidate g} {μ : ℝ} {B : g.Chart → ChartMap}

private theorem zeroWall (s : ℚ) : wall (0 : Walls d) s = 0 := by
  ext j z
  simp [wall, Walls.entry]

private theorem zeroWallProduct (ss : List ℚ) (F : Series) :
    wallProduct (0 : Walls d) ss F = F := by
  have hb (G : Series) : bracket 0 G = 0 := by
    have hdz : dz (0 : Series) = 0 := by
      ext k z
      rw [coeff_dz, map_zero]
      simp
    simp [bracket, hdz, euler]
  have hw (s : ℚ) (G : Series) : wallFlow (0 : Walls d) s G = G := by
    rw [wallFlow_eq_flow, zeroWall]
    ext k z
    rw [flow, coeff_mk, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))]
    · simp
    · intro j _ hj
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [Function.iterate_succ_apply', hb, map_zero]
      simp
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change wallFlow (0 : Walls d) s (wallProduct (0 : Walls d) ss F) = F
    rw [hw, ih]

private theorem zeroCut_image {ν : ℝ} (D : CutTower (0 : Walls d) μ ν) (F : Series) :
    D.image F = F := by
  apply PowerSeries.ext
  intro j
  rw [D.image_spec F j j (Nat.lt_succ_self j), zeroWallProduct]

/-- At zero walls, changing the cut leaves the adapted chart map itself fixed. -/
theorem LocalStandard.zeroWalls_move_cut_forward
    (hB : LocalStandard g Ω (0 : Walls d) μ B) {ν : ℝ} (hμν : μ ≤ ν) :
    LocalStandard g Ω (0 : Walls d) ν B := by
  obtain ⟨D,hD⟩ := hB.move_cut_forward hμν
  have hcut : (fun i ↦ cutChart D (B i)) = B := by
    funext i
    unfold cutChart
    rw [zeroCut_image, zeroCut_image, ChartMap.act_base, ChartMap.act_X]
    have he : tail (X * (B i).R) = (B i).R := by
      apply PowerSeries.ext
      intro j
      rw [coeff_tail, coeff_succ_X_mul]
    rw [he]
  rwa [hcut] at hD

private theorem pull_identity_pair (F : Series) : pull Series.base X F = F := by
  ext m w
  rw [Series.base, coeff_pull_C,
    Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self m))]
  · simp [coeff_X_pow]
  · intro j _ hj
    simp [coeff_X_pow, Ne.symm hj]

/-- The anomaly potential vanishes when the normalized surface has a zero-wall
presentation, regardless of the choice of cut. -/
theorem IsHarmonic.zeroWalls_potential (hΩ : Normalized g Ω) (hp : IsHarmonic g Ω p)
    (hB : LocalStandard g Ω (0 : Walls d) μ B) :
    readGlobal p.A = 0 := by
  rw [harmonicCoordinates_full.formula hΩ hp ⟨B,hB⟩ (completion_spec (0 : Walls d)),
    completion_zero, Pi.zero_apply, thetaPotential_zero_walls]

/-- On every restricted patch the harmonic image is the holomorphic expansion
in the adapted coordinates. It pulls back via B to the original chart series. -/
theorem IsHarmonic.zeroWalls_expansion (hΩ : Normalized g Ω) (hp : IsHarmonic g Ω p)
    (hB : LocalStandard g Ω (0 : Walls d) μ B) {W : Opens d.E} (F : Formal g.S W) (i : g.Chart) :
    hol (i.overOpen W).U (p.read F) ∧
      sameOn (i.overOpen W).U ((B i).act (p.read F)) (HarmonicChartData.chartSource i F) := by
  let U := (i.overOpen W).U
  obtain ⟨b, hb, _, htop⟩ := exists_irrational_btwn (show -μ / (d.n : ℝ) - 1 < -μ / d.n by linarith)
  have hn : 0 < (d.n : ℝ) := by exact_mod_cast d.hn
  have hcut : μ ≤ -b * d.n := by
    have hlt := (lt_div_iff₀ hn).mp htop
    linarith
  have hB' := hB.zeroWalls_move_cut_forward hcut
  have hpot := harmonicCoordinates_full.formula hΩ hp ⟨B,hB⟩ (completion_spec (0 : Walls d))
  let s := transportedData (completion_spec (0 : Walls d)) hb hpot
  let c := s.toChartData hB' hp.harmonic
  have hc : c.candidate = p := harmonic_unique hΩ (c.isHarmonic hp.positive hp.harmonic) hp
  have hZ : s.Z = Series.base := strictTransport_zero_walls d hb entireBase
  have hT : s.T = X := strictTransport_zero_walls d hb entireNormal
  have hreg : hol U (HarmonicChartData.chartSource i F) := by
    intro k z hz
    exact (HarmonicChartData.chartSource_analytic i F hz k).differentiableAt.differentiableWithinAt
  have hV (z : ℂ) (hz : z ∈ U) : coeff 1 ((X : Series) * (B i).R) z ≠ 0 := by
    rw [hB.1.T1 i hz.1]
    exact inv_ne_zero (conormal_ne g i hz.1)
  obtain ⟨L,hL,he⟩ := exists_hol_pull_eq U.isOpen
    (fun k ↦ ((hB.1 i).1 k).mono (show U ≤ i.U from inf_le_left))
    (fun k ↦ (hB.1.hol_normal i k).mono (show U ≤ i.U from inf_le_left))
    hreg (fun _ hz ↦ hB.1.Z0 i hz.1) (fun _ _ ↦ by simp) hV
  have hr : sameOn U (p.read F) L := by
    intro z hz k
    have hh := c.candidate_read_chart i F z hz k
    rw [hc] at hh
    change coeff k (p.read F) z = coeff k (pull (c.Z i) (c.T i) (HarmonicChartData.chartSource i F)) z at hh
    rw [hh]
    have heq : coeff k (pull (c.Z i) (c.T i) (HarmonicChartData.chartSource i F)) z =
      coeff k (pull (c.Z i) (c.T i) ((B i).act L)) z := by
      apply coeff_pull_congr
      intro j _
      rw [c.base i z hz.1]
      exact (U.isOpen.eventually_mem hz).mono fun w hw ↦ (he w hw j).symm
    rw [heq]
    have hLz : L ∈ coeffsAnalytic z := fun j ↦ (hL j).analyticAt (U.isOpen.mem_nhds hz)
    have hloc := s.chart_pull hB'.1 i hz.1 hLz k
    rw [hZ, hT, pull_identity_pair] at hloc
    exact hloc
  refine ⟨?_, ?_⟩
  · intro k z hz
    have hl := (hL k).analyticAt (U.isOpen.mem_nhds hz)
    have hh := hl.congr ((U.isOpen.eventually_mem hz).mono fun w hw ↦ (hr w hw k).symm)
    exact hh.differentiableAt.differentiableWithinAt
  · intro z hz k
    refine (show coeff k ((B i).act (p.read F)) z = coeff k ((B i).act L) z from ?_).trans (he z hz k)
    apply coeff_pull_congr
    intro j _
    rw [hB.1.Z0 i hz.1]
    exact (U.isOpen.eventually_mem hz).mono fun w hw ↦ hr w hw j

/-- In particular, changing the cut or the adapted zero-wall coordinates gives
the same descended harmonic solution. -/
theorem zeroWalls_independent
    (hΩ : Normalized g Ω) {q : Candidate g} (hp : IsHarmonic g Ω p) (hq : IsHarmonic g Ω q) :
    p = q :=
  harmonic_unique hΩ hp hq

end EllipticNeighborhoods
