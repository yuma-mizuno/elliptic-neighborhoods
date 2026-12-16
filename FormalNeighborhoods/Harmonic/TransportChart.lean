module

public import FormalNeighborhoods.Harmonic.Hamilton.Realization
public import FormalNeighborhoods.Harmonic.Rigidity

/-! A chart at a nonresonant cut and approximation from the right at any finite order. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Set
open scoped Topology ContDiff ComplexConjugate

variable {d : Data} {b μ : ℝ} {M : ℕ} {ss : List ℚ}

theorem PreservesFormOn.global {A Z R : Series} (e : PreservesFormOn d A Z R 1 univ) :
    PreservesForm d A Z R := by
  have he {F G : Series} (h : Series.sameOn univ (1 * F) G) : F = G := by
    rw [one_mul] at h
    exact PowerSeries.ext fun j ↦ funext fun z ↦ h z trivial j
  exact ⟨he e.1, he e.2.1, he e.2.2⟩

/-- The harmonic chart at the irrational cut obtained from Gaussian transport at the conjugate
period. -/
def transportChart (h : Walls d) (hs : Irrational b) : HarmonicChart h (-b*d.n) where
  c := completion h (conj d.τ)
  Z := strictTransport (completion_spec h) hs entireBase
  T := strictTransport (completion_spec h) hs entireNormal
  smoothZ := by rw [strictTransport_apply]; exact smooth_strictRead_transport _ _ _ _
  smoothT := by rw [strictTransport_apply]; exact smooth_strictRead_transport _ _ _ _
  base z := by
    rw [strictTransport_zero]
    change coeff 0 (C (R := ℂ → ℂ) id) z = z
    rw [coeff_zero_C]
    rfl
  normal_zero := (strictTransport_zero _ _ _).trans coeff_zero_X
  normal_one := (strictTransport_one _ _ _ normal_order).trans coeff_one_X
  kernelZ := by rw [strictTransport_apply]; exact kernel_strictRead_transport _ _ _ _
  kernelT := by rw [strictTransport_apply]; exact kernel_strictRead_transport _ _ _ _
  form := by
    rw [strictTransport_apply, strictTransport_apply]
    apply PreservesFormOn.global
    apply preservesForm_strictRead_transport d (completion_spec h) b _ _
      (vertical_normal_bracket (completion_spec h) hs _)
    exact (verticalLimit_order _ _ _ normal_order 0 (by decide)).trans coeff_zero_X
  deckZ m tt ht a n := by
    rw [← hamiltonStep_eq_standardStep]
    exact PowerSeries.jet_eq_jet_iff.mpr (strictTransport_deckZ (completion_spec h) hs ht a n)
  deckT m tt ht a n := by
    rw [← hamiltonStep_eq_standardStep]
    exact PowerSeries.jet_eq_jet_iff.mpr (strictTransport_deckT (completion_spec h) hs ht a n)

theorem IsSlopeList.irrational_cut (hs : IsSlopeList d μ M ss) :
    ∃ b : ℝ, Irrational b ∧ IsSlopeList d (-b*d.n) M ss := by
  have hn : (0 : ℝ) < d.n := by exact_mod_cast d.hn
  have hu : ∃ t : ℝ, μ < t ∧ t ≤ μ+d.n ∧ ∀ s ∈ ss, t ≤ (s : ℝ) := by
    cases ss with
    | nil => exact ⟨μ+d.n, by linarith, le_rfl, by simp⟩
    | cons s ss =>
      refine ⟨s, ((hs.2 s).mp List.mem_cons_self).1, ((hs.2 s).mp List.mem_cons_self).2.1, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact le_rfl
      · exact_mod_cast (List.pairwise_cons.mp hs.1).1 q hq' |>.le
  obtain ⟨t,ht,hnt,ht'⟩ := hu
  obtain ⟨b,hb,hb₁,hb₂⟩ := exists_irrational_btwn (div_lt_div_of_pos_right (neg_lt_neg ht) hn)
  have hlo : μ < -b*d.n := by rw [neg_mul]; linarith [(lt_div_iff₀ hn).mp hb₂]
  have hhi : -b*d.n < t := by rw [neg_mul]; linarith [(div_lt_iff₀ hn).mp hb₁]
  have hc := hhi.trans_le hnt
  refine ⟨b,hb,hs.1,fun s ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h' := (hs.2 s).mp h
    exact ⟨hhi.trans_le (ht' s h), h'.2.1.trans (by linarith), h'.2.2⟩
  · obtain ⟨hl,hu,m,hm,hmM,p,hp⟩ := h
    apply (hs.2 s).mpr
    refine ⟨hlo.trans hl, ?_, m,hm,hmM,p,hp⟩
    by_contra! hupper
    have hm' : s - d.n ∈ ss := by
      apply (hs.2 _).mpr
      push_cast
      refine ⟨by linarith, by linarith, m, hm, hmM, p - d.n*m, ?_⟩
      push_cast
      rw [sub_mul, hp]
    have := ht' _ hm'
    push_cast at this
    linarith

end FormalNeighborhoods
