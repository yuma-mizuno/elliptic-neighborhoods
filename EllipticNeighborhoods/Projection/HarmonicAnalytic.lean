module

public import EllipticNeighborhoods.Analysis.RealAnalytic
public import EllipticNeighborhoods.Completion.Equation
public import EllipticNeighborhoods.Projection.Harmonic
import TauCeti.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Complex Filter PowerSeries Series TauCeti TopologicalSpace
open scoped ComplexConjugate ContDiff Topology

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {p : Candidate g}
  {W : Opens d.E}

private theorem analyticAt_frame (d : Data) (m : ℕ) (z : ℂ) :
    AnalyticAt ℝ (frame d m) z := by
  have hs : AnalyticAt ℝ (fun w : ℂ ↦ (d.s w : ℂ)) z :=
    (ofRealCLM.analyticAt _).comp ((imCLM.analyticAt z).div_const (c := d.τ.im))
  exact (analyticAt_cexp.contDiffAt.restrict_scalars ℝ).analyticAt.comp
    (analyticAt_const.mul (hs.pow 2))

theorem analyticAt_coeff_thetaPotential (h : Walls d) (m : ℕ) (z : ℂ) :
    AnalyticAt ℝ (coeff m (thetaPotential h)) z := by
  rw [thetaPotential, coeff_mk]
  refine (analyticAt_const.mul (analyticAt_frame d m z)).mul
    (Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul ?_)
  have hσ : AnalyticAt ℂ (sigma d m j).val z :=
    (mem_thetaSections_iff.mp (sigma d m j).property).1.analyticAt z
  have hσr : AnalyticAt ℝ (sigma d m j).val z :=
    (hσ.contDiffAt.restrict_scalars ℝ).analyticAt
  exact analyticAt_const.mul
    ((conjCLE.analyticAt _).comp ((analyticAt_frame d m z).mul hσr))

theorem HasFormula.analyticAt_coeff {A : Series} {h : Walls d} (ha : HasFormula A h)
    (m : ℕ) (z : ℂ) : AnalyticAt ℝ (coeff m A) z := by
  obtain ⟨H, _, _, rfl⟩ := ha
  exact analyticAt_coeff_thetaPotential (H (conj d.τ)) m z

private theorem analyticAt_coeff_nabla {F : Series} {m : ℕ} {z : ℂ}
    (h : AnalyticAt ℝ (coeff m F) z) : AnalyticAt ℝ (coeff m (nabla d F)) z := by
  rw [nabla, coeff_mk]
  have hw : AnalyticAt ℝ (fun w ↦ wirtingerDeriv (coeff m F) w 1) z := by
    simp only [wirtingerDeriv_apply, mul_one, smul_eq_mul]
    exact analyticAt_const.mul ((h.fderiv_apply analyticAt_const).sub
      (analyticAt_const.mul (h.fderiv_apply analyticAt_const)))
  have hc : AnalyticAt ℝ (thetaConnectionForm d.n d.τ) z := by
    rw [funext fun w ↦ thetaConnectionForm_def (k := d.n) (τ := d.τ) w]
    have hi : AnalyticAt ℝ (fun w : ℂ ↦ ((w.im : ℝ) : ℂ)) z :=
      (ofRealCLM.comp imCLM).analyticAt _
    exact (analyticAt_const.mul hi).div_const
  exact hw.sub ((hc.mul analyticAt_const).mul h)

private theorem coeff_kernel_product (d : Data) (A F : Series) (m : ℕ) (z : ℂ) :
    coeff m (euler A * nabla d F) z =
      ∑ q ∈ Finset.antidiagonal m, if q.1 = 0 then 0
        else (q.1 : ℂ) * coeff q.1 A z * coeff q.2 (nabla d F) z := by
  rw [coeff_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Pi.mul_apply, coeff_euler, Pi.natCast_apply]
  split <;> simp_all

/-- The kernel equation is triangular. Each conjugate derivative is an analytic expression
in lower coefficients once the potential is analytic. -/
theorem analyticAt_coeff_of_mem_kernel {A : Global d} {F : Local d W}
    (hF : InKernel A F) (hA : ∀ k z, AnalyticAt ℝ (coeff k (readGlobal A)) z)
    (m : ℕ) {z : ℂ} (hz : z ∈ lifts d W) : AnalyticAt ℝ (coeff m (readLocal F)) z := by
  have hs := ((mem_range_readSection_iff F).mp hF.1).1
  let L : Series := readLocal F
  induction m using Nat.strong_induction_on generalizing z with
  | ind m ih =>
      let N : ℂ → ℂ := fun w ↦
        ∑ q ∈ Finset.antidiagonal m, if q.1 = 0 then 0
          else (q.1 : ℂ) * coeff q.1 (readGlobal A) w * coeff q.2 (nabla d L) w
      apply analyticAt_of_conjWirtingerDeriv
        (g := fun w ↦ N w / (d.τ - conj d.τ))
      · filter_upwards [(lifts d W).isOpen.eventually_mem hz] with w hw
        exact ((hs m).contDiffAt ((lifts d W).isOpen.mem_nhds hw)).differentiableAt (by simp)
      · refine (Finset.analyticAt_fun_sum _ fun q hq ↦ ?_).div_const
        by_cases hq₀ : q.1 = 0
        · simpa only [ite_eq_left hq₀] using (analyticAt_const (v := (0 : ℂ)))
        · simp only [ite_eq_right hq₀]
          have hlt : q.2 < m := by
            have he := Finset.mem_antidiagonal.1 hq
            omega
          exact (analyticAt_const.mul (hA q.1 z)).mul (analyticAt_coeff_nabla (ih q.2 hlt hz))
      · filter_upwards [(lifts d W).isOpen.eventually_mem hz] with w hw
        apply (eq_div_iff (sub_ne_zero.mpr (period_ne_conj d.hτ))).2
        have h := hF.2 w hw m
        rw [kernelOp, map_add, Pi.add_apply, Series.D, coeff_mk, normalD, map_zero,
          Pi.zero_apply, coeff_kernel_product] at h
        change -(d.τ - conj d.τ) * conjWirtingerDeriv (coeff m L) w 1 + N w = 0 at h
        linear_combination -h

theorem IsHarmonic.analyticAt_coeff_read (hp : IsHarmonic g Ω p)
    {h : Walls d} (ha : HasFormula (readGlobal p.A) h) (F : Formal g.S W) (m : ℕ)
    {z : ℂ} (hz : z ∈ lifts d W) : AnalyticAt ℝ (coeff m (p.read F)) z :=
  analyticAt_coeff_of_mem_kernel (hp.kernel F) ha.analyticAt_coeff m hz

/-- When the harmonic potential has the theta formula, the local analytic numerator quotients
glue to the unique real-analytic expansion required in P2. -/
theorem exists_harmonicExpansion (hp : IsHarmonic g Ω p) {h : Walls d}
    (ha : HasFormula (readGlobal p.A) h) {m : ℕ} (a : Am g.S m) :
    ∃! F : Series, HarmonicExpansion g p a F :=
  exists_harmonicExpansion_of_analytic hp a fun i F k _z hz ↦
    (hp.analyticAt_coeff_read ha F k (i.mapsTo hz)).contDiffAt

end EllipticNeighborhoods
