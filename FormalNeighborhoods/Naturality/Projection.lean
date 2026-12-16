module

public import FormalNeighborhoods.Naturality.Transport.Basic

/-! Orthogonal projection onto each positive theta level is independent
of a constant rescaling of the Hermitian metric. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}

open CategoryTheory TauCeti
variable {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}
    {P : Cylinder d Y} {Q : Cylinder d' Y'}
    {s : HarmonicChart h μ} {t : HarmonicChart h' ν}
    {L : formalPlane ⟶ formalPlane} {A : Marking d d'}


variable {a : ℕ} {F G : Series}

theorem thetaLevel_pairing (d : Data) (x : ThetaVector d.n a) (hm : m ≤ a)
    (j : Fin (d.n*m)) :
    thetaPairing d m (thetaLevel d x m hm).val j = x.2 ⟨⟨m, Nat.lt_succ_of_le hm⟩, j⟩ := by
  have hp : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simpa [h] using j.isLt
  have e : (thetaLevel d x m hm).val = (fun z ↦ ∑ i, x.2 ⟨⟨m, Nat.lt_succ_of_le hm⟩,i⟩ *
      (sigma d m i).val z) := by
    funext z
    rw [thetaLevel_positive d hm hp,normalizedBasis_apply]
    simp
  rw [e]
  exact thetaPairing_apply_expansion d m (fun i ↦ x.2 ⟨⟨m,Nat.lt_succ_of_le hm⟩,i⟩) j

theorem HarmonicChart.value_test (s : HarmonicChart h μ) (eF : Entire F) (hp : 0 < m)
    (hm : m ≤ a) (g : ThetaPiece d m) :
    torusMean d (testDual d m g * (thetaLevel d (s.value a F) m hm).val) =
      torusMean d (testDual d m g * coeff (a-m) (s.numerator a F)) := by
  let v := (normalizedBasis d m hp).symm g
  have eg : g = ∑ i, v i • sigma d m i :=
    ((normalizedBasis d m hp).apply_symm_apply g).symm.trans (normalizedBasis_apply _ _ _ v)
  have hc := (mem_thetaSections_iff.mp (thetaLevel d (s.value a F) m hm).property).1.continuous
  rw [eg,testDual_expansion,Finset.sum_mul,Finset.sum_mul,torusMean_sum,torusMean_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc,smul_mul_assoc,torusMean_smul,torusMean_smul]
    congr 1
    apply mul_left_cancel₀ (rootMass_ne_zero d hp)
    rw [← thetaPairing_test,← thetaPairing_test,thetaLevel_pairing]
    rfl
  · exact fun i _ ↦ ((testDual_continuous _).const_smul _).mul (s.continuous_numerator _ eF _)
  · exact fun i _ ↦ ((testDual_continuous _).const_smul _).mul hc

theorem PoleLaw.map_level {f : ℂ → ℂ} (e : PoleLaw d a (a-m) f) (hm : m ≤ a)
    (l : ℤ × ℤ) (z : ℂ) : f (d.shift l z) = d.factor l z ^ m * f z := by
  simpa only [Nat.sub_sub_self hm] using e.positive (Nat.sub_le _ _) l z

/-- The harmonic coordinate of a transported numerator is the theta-coordinate pullback of its
original harmonic coordinate. -/
theorem ThetaPullback.value_compare (s : HarmonicChart h μ) (t : HarmonicChart h' ν)
    (R : ThetaPullback A) (eG : Entire G)
    (hG : PoleLaws d' a (a+1) (t.numerator a G))
    (he : JetEq (a+1) (C A.r ^ a * s.numerator a F) (A.transport (t.numerator a G))) :
    s.value a F = R.B a (t.value a G) := by
  have pair_eq (m : ℕ) (hm : m ≤ a) :
      coeff (a-m) (s.numerator a F) =
        (fun z ↦ (A.r z)⁻¹ ^ m * coeff (a-m) (t.numerator a G) (A.point z)) := by
    funext z
    have e := congrFun (he (a-m) (by omega)) z
    rw [← map_pow,coeff_C_mul,Pi.mul_apply,Pi.pow_apply,A.coeff_transport,
      pow_sub₀ _ (A.unit z) hm] at e
    rw [inv_pow]
    field_simp [A.unit z] at e ⊢
    exact e
  apply Prod.ext
  · rw [R.scalar]
    have hp : DoublyPeriodic d' (coeff a (t.numerator a G)) := by
      intro l z
      simpa using (hG a (by omega)).positive (le_refl _) l z
    change torusMean d (coeff a (s.numerator a F)) = _
    have e := pair_eq 0 (Nat.zero_le _)
    simp only [Nat.sub_zero,pow_zero,one_mul] at e
    rw [e]
    exact hp.mean_mark (t.continuous_numerator _ eG _) A
  · funext i
    let m := i.1.val
    have hm : m ≤ a := Nat.le_of_lt_succ i.1.isLt
    have hp : 0 < m := thetaIndex_positive i
    let y := t.value a G
    have eq (g : ThetaPiece d m) :
        torusMean d (testDual d m g * (thetaLevel d (R.B a y) m hm).val) =
        torusMean d (testDual d m g * coeff (a-m) (s.numerator a F)) := by
      obtain ⟨g',rfl⟩ := (R.T m).surjective g
      apply mul_left_cancel₀ (A.metricRatio_ne_zero m)
      let H := thetaLevel d' y m hm
      rw [R.levels,show (R.T m H).val = (fun z ↦ (A.r z)⁻¹ ^ m * H.val (A.point z)) from
        funext (R.eval m H),pair_eq m hm,
        R.testDual_mean (mem_thetaSections_iff.mp H.property).1.continuous (thetaPiece_shift H),
        R.testDual_mean (t.continuous_numerator _ eG _) ((hG (a-m) (by omega)).map_level hm)]
      exact t.value_test eG hp hm g'
    have h := thetaLevel_pairing d (R.B a y) hm i.2
    rw [thetaPairing_test,eq,← thetaPairing_test] at h
    exact h

end FormalNeighborhoods
