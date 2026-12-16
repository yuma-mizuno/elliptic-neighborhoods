module

public import FormalNeighborhoods.Completion.Parameters
public import FormalNeighborhoods.Completion.Walls
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Parameter dependence of normalized primitives

Integrate from a fixed point in the lower half-plane, then let that point
tend to the lower end. Uniformity is needed only on compact parameter sets.
-/

public section
noncomputable section
namespace FormalNeighborhoods.WallFamily
open Filter MeasureTheory Set Complex
open scoped Topology

variable {n r : ℕ} (F : WallFamily n r)

theorem isOpen_extendedDomain : IsOpen F.extendedDomain :=
  (F.isOpen.preimage continuous_fst).inter
    (isOpen_lt (continuous_im.comp continuous_snd) continuous_const)

private theorem segment_mem {v u : ℂ} (hv : v.im < 0) (hu : u.im < 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (v + (t : ℂ) * (u-v)).im < 0 := by
  simp only [add_im, mul_im, ofReal_im, ofReal_re, zero_mul, add_zero, sub_im]
  rcases ht.1.eq_or_lt with h | h
  · simp [← h, hv]
  nlinarith [mul_neg_of_pos_of_neg h hu, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hv.le]

private theorem analytic_segment {f : Parameters r × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f F.extendedDomain) {v : ℂ} (hv : v.im < 0) :
    AnalyticOnNhd ℂ (fun q : Parameters r × ℂ ↦
      ∫ t : ℝ in 0..1, (q.2-v) * f (q.1, v + t * (q.2-v))) F.extendedDomain := by
  intro q hq
  let φ : ℝ → ℂ := fun t ↦ ((projIcc 0 1 zero_le_one t : ℝ) : ℂ)
  have hφ : Continuous φ := continuous_ofReal.comp (continuous_subtypeVal.comp continuous_projIcc)
  have hφK (t : ℝ) : φ t ∈ ofReal '' Icc (0 : ℝ) 1 :=
    ⟨_, (projIcc 0 1 zero_le_one t).property, rfl⟩
  let G := fun z : (Parameters r × ℂ) × ℂ ↦ (z.1.2-v) * f (z.1.1, v + z.2 * (z.1.2-v))
  have hkernel : ∀ y ∈ ofReal '' Icc (0 : ℝ) 1, AnalyticAt ℂ G (q, y) := by
    rintro _ ⟨t, ht, rfl⟩
    have H := hf (q.1, v + t * (q.2-v)) ⟨hq.1, segment_mem hv hq.2 ht⟩
    have ha : AnalyticAt ℂ (fun z : (Parameters r × ℂ) × ℂ ↦ z.1.2 - v) (q, (t : ℂ)) :=
      (analyticAt_snd.comp analyticAt_fst).sub analyticAt_const
    have hb : AnalyticAt ℂ (fun z : (Parameters r × ℂ) × ℂ ↦
        (z.1.1, v + z.2 * (z.1.2-v))) (q,(t : ℂ)) :=
      (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_const.add (analyticAt_snd.mul ha))
    exact ha.mul (H.comp_of_eq hb rfl)
  have h := TauCeti.analyticAt_integral_smul (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (isCompact_Icc.image continuous_ofReal) hφ hφK hkernel
    (integrable_const (1 : ℂ))
  convert h using 2 with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [φ, G, one_smul, projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)]

theorem analytic_primitive {f : Parameters r × ℂ → ℂ} {H : Parameters r → ℂ → ℂ}
    {g : Parameters r → ℂ} (hg : AnalyticOnNhd ℂ g F.domain)
    (hf : AnalyticOnNhd ℂ f F.extendedDomain)
    (hd : ∀ p ∈ F.domain, ∀ z : ℂ, z.im < 0 → HasDerivAt (H p) (f (p,z)) z)
    (ht : F.HasLimit H g) :
    AnalyticOnNhd ℂ (fun q ↦ H q.1 q.2) F.extendedDomain := by
  let A (v : ℂ) (q : Parameters r × ℂ) := g q.1 + (H q.1 q.2 - H q.1 v)
  have hA (v : ℂ) (hv : v.im < 0) : AnalyticOnNhd ℂ (A v) F.extendedDomain := by
    have hga : AnalyticOnNhd ℂ (fun q : Parameters r × ℂ ↦ g q.1) F.extendedDomain :=
      fun q hq ↦ (hg q.1 hq.1).comp_of_eq (f := Prod.fst) analyticAt_fst rfl
    refine AnalyticOnNhd.congr F.isOpen_extendedDomain (hga.add (F.analytic_segment hf hv)) ?_
    intro q hq
    let l (t : ℝ) := v + (t : ℂ) * (q.2 - v)
    have hmem (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : (l t).im < 0 :=
      segment_mem hv hq.2 (by simpa only [uIcc_of_le zero_le_one] using ht)
    have hder (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (H q.1 ∘ l) ((q.2-v) * f (q.1, l t)) t := by
      have hl : HasDerivAt l (q.2-v) t := by
        simpa [l] using (((hasDerivAt_id' (t : ℂ)).mul_const (q.2-v)).const_add v).comp_ofReal
      exact (hd q.1 hq.1 _ (hmem t ht)).scomp t hl
    have hc : ContinuousOn (fun t ↦ (q.2-v) * f (q.1, l t)) (uIcc (0 : ℝ) 1) :=
      continuousOn_const.mul (hf.continuousOn.comp (f := fun t ↦ (q.1, l t))
        (by unfold l; fun_prop) (fun t ht ↦ ⟨hq.1, hmem t ht⟩))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc.intervalIntegrable
    simpa [A, l] using congrArg (g q.1 + ·) h
  have hlim : TendstoLocallyUniformlyOn A (fun q ↦ H q.1 q.2)
      (comap Complex.im atBot) F.extendedDomain := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact F.isOpen_extendedDomain]
    intro K hK hc
    have e := ht (Prod.fst '' K) (by rintro _ ⟨q,hq,rfl⟩; exact (hK hq).1)
      (hc.image continuous_fst)
    rw [Metric.tendstoUniformlyOn_iff] at e ⊢
    intro ε hε
    filter_upwards [e ε hε] with v hv
    intro q hq
    have h := hv q.1 ⟨q,hq,rfl⟩
    rw [dist_comm, dist_eq_norm] at h
    dsimp only [A]
    rw [dist_eq_norm, show H q.1 q.2 - (g q.1 + (H q.1 q.2 - H q.1 v)) =
      H q.1 v - g q.1 by abel]
    exact h
  have := im_atBot_neBot
  have hdiff := hlim.differentiableOn_of_locallyCompactSpace
    ((tendsto_comap.eventually (eventually_lt_atBot (0 : ℝ))).mono
      (fun v hv ↦ (hA v hv).differentiableOn)) F.isOpen_extendedDomain
  exact fun q hq ↦ hdiff.analyticAt_of_finiteDimensional (F.isOpen_extendedDomain.mem_nhds hq)

end FormalNeighborhoods.WallFamily
