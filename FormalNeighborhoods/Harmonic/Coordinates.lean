module

public import FormalNeighborhoods.Harmonic.TransportChart

/-! Gluing the charts at finite levels. Each level can use a different
nonresonant cut because the comparison theorem controls every lower jet. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d : Data} {μ ν : ℝ} {M : ℕ} {F G : Series}

theorem JetEq.D (he : JetEq M F G) (d : Data) : JetEq M (D d F) (D d G) := by
  intro j hj
  simp only [Series.D, coeff_mk, he j hj]

theorem JetEq.nabla (he : JetEq M F G) (d : Data) : JetEq M (nabla d F) (nabla d G) := by
  intro j hj
  simp only [Series.nabla, coeff_mk, he j hj]

theorem JetEq.neg (he : JetEq M F G) : JetEq M (-F) (-G) := by
  intro j hj
  rw [map_neg, map_neg, he j hj]

theorem JetEq.sub {U V : Series} (he : JetEq M F G) (hu : JetEq M U V) :
    JetEq M (F-U) (G-V) := by
  intro j hj
  rw [map_sub,map_sub,he j hj,hu j hj]

theorem JetEq.kernel (he : JetEq M F G) (d : Data) (A : Series) :
    JetEq M (kernelOp d A F) (kernelOp d A G) :=
  (he.D d).add ((JetEq.refl _).mul (he.nabla d))

theorem JetEq.pull {U V : Series} (he : JetEq (M+1) F G) (hu : JetEq (M+1) U V) (A : Series) :
    JetEq (M+1) (pull F U A) (pull G V A) := by
  intro j hj
  funext z
  exact AgreeAt.pull (Nat.succ_pos M) (fun i hi ↦ congrFun (he i hi) z)
    (fun i hi ↦ congrFun (hu i hi) z) A j hj

private theorem form_of_jets {A Z R : Series}
    (h : ∀ M : ℕ, ∃ U V, JetEq (M+1) Z U ∧ JetEq (M+1) R V ∧ PreservesForm d A U V) :
    PreservesForm d A Z R := by
  let c : Series := C (fun w ↦ TauCeti.thetaConnectionForm d.n d.τ w)
  refine ⟨?_,?_,?_⟩
  all_goals
    apply PowerSeries.ext
    intro m
    obtain ⟨U,V,hZ,hR,hf⟩ := h m
    have hl := hR.add hR.euler
    have hz := (hR.nabla d).sub ((JetEq.refl c).mul hR)
    have hb := (hR.D d).neg
    have hm := Nat.lt_succ_self m
  · rw [((hl.mul (hZ.nabla d)).sub (hz.mul hZ.euler)) m hm, hR m hm, hf.1]
  · rw [((hl.mul (hZ.D d).neg).sub (hb.mul hZ.euler)) m hm,
      (hR.mul (JetEq.refl (euler A))) m hm, hf.2.1]
  · rw [((hz.mul (hZ.D d).neg).sub (hb.mul (hZ.nabla d))) m hm,
      (hR.mul (JetEq.refl (nabla d A))) m hm, hf.2.2]

/-- At any cut the wall data admit a harmonic chart with the prescribed finite-jet relation to the
standard deck action. -/
theorem exists_harmonicChart (h : Walls d) (μ : ℝ) :
    ∃ s : HarmonicChart h μ, s.c = completion h (conj d.τ) := by
  classical
  have hc (M : ℕ) : ∃ ν : ℝ, ∃ s : HarmonicChart h ν, s.c = completion h (conj d.τ) ∧
      ∀ m ≤ M, ∀ ss, IsSlopeList d μ m ss → IsSlopeList d ν m ss := by
    obtain ⟨ss,hs⟩ := exists_isSlopeList d μ M
    obtain ⟨b,hb,ht⟩ := hs.irrational_cut
    refine ⟨_,transportChart h hb,rfl,fun m hm tt hh ↦ ?_⟩
    rw [hh.eq (hs.filter_hitsDegree hm)]
    exact ht.filter_hitsDegree hm
  choose ν s he hs using hc
  let Z : Series := PowerSeries.mk fun j ↦ coeff j (s j).Z
  let T : Series := PowerSeries.mk fun j ↦ coeff j (s (j-1)).T
  have hZ (m : ℕ) : JetEq (m+1) Z (s m).Z := by
    intro j hj
    obtain ⟨ss,hss⟩ := exists_isSlopeList d μ j
    rw [show coeff j Z = _ from coeff_mk _ _]
    exact ((s j).agree_jets (s m) (hs j j le_rfl ss hss)
      (hs m j (by omega) ss hss)).2.1 j (by omega)
  have hT (m : ℕ) : JetEq (m+2) T (s m).T := by
    intro j hj
    obtain ⟨ss,hss⟩ := exists_isSlopeList d μ (j-1)
    rw [show coeff j T = _ from coeff_mk _ _]
    exact ((s (j-1)).agree_jets (s m) (hs _ _ le_rfl ss hss)
      (hs m _ (by omega) ss hss)).2.2 j (by omega)
  refine ⟨⟨completion h (conj d.τ), Z,T,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro j
    rw [hZ j j (by omega)]
    exact (s j).smoothZ j
  · intro j
    rw [hT j j (by omega)]
    exact (s j).smoothT j
  · rw [hZ 0 0 (by omega)]
    exact (s 0).base
  · rw [hT 0 0 (by omega), (s 0).normal_zero]
  · rw [hT 0 1 (by omega), (s 0).normal_one]
  · apply PowerSeries.ext
    intro j
    rw [← he j, (hZ j).kernel d _ j (by omega), (s j).kernelZ]
  · apply PowerSeries.ext
    intro j
    rw [← he j, (hT j).kernel d _ j (by omega), (s j).kernelT]
  · apply form_of_jets
    intro m
    refine ⟨(s m).Z, tail (s m).T, hZ m, ?_, by rw [← he m]; exact (s m).form⟩
    intro j hj
    simp only [tail,coeff_mk,hT m (j+1) (by omega)]
  · intro m ss ht a b
    have et := (hT m).mono (Nat.le_succ (m+1))
    have ev := PowerSeries.jet_eq_jet_iff.mp ((s m).deckZ m ss (hs m m le_rfl ss ht) a b)
    exact PowerSeries.jet_eq_jet_iff.mpr fun j hj ↦
      (((hZ m).deckPull d _ j hj).trans (ev j hj)).trans (((hZ m).pull et _ j hj).symm)
  · intro m ss ht a b
    have et := (hT m).mono (Nat.le_succ (m+1))
    have ev := PowerSeries.jet_eq_jet_iff.mp ((s m).deckT m ss (hs m m le_rfl ss ht) a b)
    exact PowerSeries.jet_eq_jet_iff.mpr fun j hj ↦
      ((et.deckPull d _ j hj).trans (ev j hj)).trans (((hZ m).pull et _ j hj).symm)

/-- The wall data determine a unique harmonic chart at the given cut. -/
theorem existsUnique_harmonicCoordinates (h : Walls d) (μ : ℝ) :
    Nonempty (Unique (HarmonicChart h μ)) := by
  obtain ⟨s,_⟩ := exists_harmonicChart h μ
  exact ⟨⟨⟨s⟩, fun t ↦ t.unique s⟩⟩

/-- At any cut, harmonic charts exist and recover the same unique completion at the conjugate
period. -/
theorem harmonic_completion {d : Data} (h : Walls d) (μ : ℝ) :
    ∃ H : ℂ → Walls d, (∀ K, IsCompletion h K ↔ K = H) ∧
      Nonempty (HarmonicChart h μ) ∧ ∀ s : HarmonicChart h μ, s.c = H (conj d.τ) := by
  obtain ⟨s, hs⟩ := exists_harmonicChart h μ
  have hH := completion_spec h
  refine ⟨completion h, ?_, ⟨s⟩, fun t ↦ ?_⟩
  · intro K
    exact ⟨fun hK ↦ hK.unique hH, fun e ↦ e.symm ▸ hH⟩
  · rw [t.unique s, hs]

/-- Every harmonic chart realizes the canonical solution at the conjugate period. -/
theorem harmonicCoordinates_eq_completion {h : Walls d} {μ : ℝ} (s : HarmonicChart h μ) :
    s.c = completion h (conj d.τ) := by
  obtain ⟨H, unique, _, charts⟩ := harmonic_completion h μ
  rw [(unique _).mp (completion_spec h), charts s]

end FormalNeighborhoods
