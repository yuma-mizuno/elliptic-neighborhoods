module

public import FormalNeighborhoods.Harmonic.Formal.Discrepancy
public import FormalNeighborhoods.Harmonic.Theta.Dual
public import FormalNeighborhoods.Harmonic.Action
public import FormalNeighborhoods.Theta.Pullback

/-! Uniqueness to a finite order. Only the slope list through that order
enters the argument, so the two cuts may differ. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d : Data} {h : Walls d} {μ ν : ℝ} {m : ℕ}

theorem thetaPotential_sub (c e : Walls d) :
    thetaPotential (c-e) = thetaPotential c - thetaPotential e := by
  ext j z
  simp only [thetaPotential, coeff_mk, map_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
    mul_sub]

theorem thetaPotential_injective_at (c e : Walls d)
    (he : coeff m (thetaPotential c) = coeff m (thetaPotential e)) : c m = e m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · funext i
    simpa using i.isLt
  have hz : coeff m (thetaPotential (c-e)) = 0 := by rw [thetaPotential_sub, map_sub, he, sub_self]
  let w := normalizedBasis d m hm (fun i ↦ conj ((c-e) m i))
  have hw : w = 0 := by
    refine Subtype.ext (funext fun z ↦ ?_)
    have hx := congrFun hz z
    have hr : (Real.sqrt (2*d.n*m*d.τ.im) : ℂ) ≠ 0 := by
      have := d.hn
      have := d.hτ
      positivity
    have hs : (∑ i, (c-e) m i * eta d m i z) = 0 := by
      rw [thetaPotential, coeff_mk, Pi.zero_apply] at hx
      exact (mul_eq_zero.mp hx).resolve_left (mul_ne_zero
        (neg_ne_zero.mpr (inv_ne_zero kappa_ne_zero)) (Complex.exp_ne_zero _))
    have h' : (Real.sqrt (2*d.n*m*d.τ.im) : ℂ) * conj (frame d m z) * conj (w.val z) = 0 := by
      rw [← hs]
      simp only [w, normalizedBasis_apply, Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul,
        Pi.smul_apply, smul_eq_mul, map_sum, map_mul, eta, Complex.conj_conj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp
      ((mul_eq_zero.mp h').resolve_left
        (mul_ne_zero hr (by simp [frame])))
  have hf := (normalizedBasis d m hm).injective (hw.trans (map_zero _).symm)
  funext i
  apply (starRingEnd ℂ).injective
  simpa [sub_eq_zero] using congrFun hf i

namespace HarmonicChart
variable (s : HarmonicChart h μ) (t : HarmonicChart h ν)

theorem nabla_base (z : ℂ) : coeff 0 (nabla d s.Z) z = 1 := by
  have he : coeff 0 s.Z = id := funext s.base
  rw [nabla, coeff_mk, he]
  simp

theorem kernel_difference (z : ℂ)
    (hA : JetEq m (thetaPotential s.c) (thetaPotential t.c)) (hZ : JetEq m s.Z t.Z) :
    normalD d.τ (coeff m s.Z - coeff m t.Z) z =
      -(m : ℂ) * (coeff m (thetaPotential s.c) - coeff m (thetaPotential t.c)) z := by
  have ha : AgreeAt z m (thetaPotential s.c) (thetaPotential t.c) :=
    fun k hk ↦ congrFun (hA k hk) z
  have hn : AgreeAt z m (nabla d s.Z) (nabla d t.Z) := by
    intro k hk
    simp only [nabla, coeff_mk, hZ _ hk]
  have he := congrArg (fun U : Series ↦ coeff m U z)
    (s.kernelZ.trans t.kernelZ.symm)
  replace he := sub_eq_zero.mpr he
  rw [kernelOp, kernelOp, map_add, map_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm,
    coeff_mul_diff ha.euler hn, s.nabla_base, coeff_euler, coeff_euler, coeff_euler, D, D,
    coeff_mk, coeff_mk] at he
  simp only [Pi.mul_apply, Pi.natCast_apply, Nat.cast_zero, Pi.zero_apply, zero_mul, mul_one,
    add_zero] at he
  have h₁ := (s.smoothZ m).differentiable (by simp) z
  have h₂ := (t.smoothZ m).differentiable (by simp) z
  rw [normalD, TauCeti.conjWirtingerDeriv_sub h₁ h₂,
    show ∀ f g : ℂ → ℂ, (TauCeti.conjWirtingerDeriv f z - TauCeti.conjWirtingerDeriv g z) 1 =
      TauCeti.conjWirtingerDeriv f z 1 - TauCeti.conjWirtingerDeriv g z 1 from fun _ _ ↦ rfl,
    mul_sub, Pi.sub_apply]
  unfold normalD at he
  linear_combination he

theorem base_difference_deck {ss : List ℚ} (hs : IsSlopeList d μ m ss)
    (ht : IsSlopeList d ν m ss) (hm : 0 < m) (hZ : JetEq m s.Z t.Z)
    (hT : JetEq (m+1) s.T t.T) :
    CoefficientLaw d m (coeff m s.Z - coeff m t.Z) := by
  have pos (a : ℤ) (b : ℕ) :
      coeff m (deckPull d (a,b) (s.Z - t.Z)) = coeff m (s.Z - t.Z) := by
    let A := (standardStep h ss)^[b] (Series.base + C (fun _ ↦ (a : ℂ)))
    have he : coeff 0 A = fun z ↦ z + b*d.τ + a := by
      funext z
      simp only [A, ← hamiltonStep_eq_standardStep, coeff_zero_standardIterate, map_add,
        coeff_zero_C, Series.base, Pi.add_apply, id_eq]
    funext z
    rw [deckPull_sub, map_sub, map_sub,
      PowerSeries.jet_eq_jet_iff.mp (s.deckZ m ss hs a b) m (Nat.lt_succ_self _),
      PowerSeries.jet_eq_jet_iff.mp (t.deckZ m ss ht a b) m (Nat.lt_succ_self _),
      Pi.sub_apply, Pi.sub_apply,
      coeff_pull_diff hm (fun j hj ↦ congrFun (hZ j hj) z) (fun j hj ↦ congrFun (hT j hj) z)
        (congrFun t.normal_zero z) A, he]
    simp
  intro l z
  suffices he : coeff m (deckPull d l (s.Z - t.Z)) = coeff m (s.Z - t.Z) by
    simpa only [deckPull, coeff_mk, map_sub] using congrFun he z
  rcases l with ⟨a,b⟩
  rcases le_total 0 b with hb | hb
  · simpa only [Int.toNat_of_nonneg hb] using pos a b.toNat
  have hneg : coeff m (deckPull d (-(a,b)) (s.Z - t.Z)) = coeff m (s.Z-t.Z) := by
    simpa only [Int.toNat_of_nonneg (neg_nonneg.mpr hb)] using! pos (-a) (-b).toNat
  have hcom := congrArg (coeff m) (deckPull_comp d (a,b) (-(a,b)) (s.Z - t.Z))
  rw [add_neg_cancel] at hcom
  have ez : deckPull d 0 (s.Z - t.Z) = s.Z - t.Z := by
    ext j w
    simp [deckPull, Data.shift, Data.factor, TauCeti.thetaFactor_def]
  rw [ez] at hcom
  refine Eq.trans ?_ hcom
  funext w
  rw [deckPull, coeff_mk, deckPull, coeff_mk, hneg]

theorem fiber_step (hm : 0 < m) (hZ : JetEq (m+1) s.Z t.Z)
    (hT : JetEq (m+1) s.T t.T) : coeff (m+1) s.T = coeff (m+1) t.T := by
  funext z
  let c : Series := C (fun w ↦ TauCeti.thetaConnectionForm d.n d.τ w)
  have hR : JetEq m (tail s.T) (tail t.T) :=
    fun k hk ↦ by rw [tail, tail, coeff_mk, coeff_mk, hT (k+1) (by omega)]
  have he := congrArg₂ (· - ·) (congrFun (congrArg (coeff m) s.form.1) z)
    (congrFun (congrArg (coeff m) t.form.1) z)
  have h₁ : AgreeAt z m (tail s.T) (tail t.T) := fun j hj ↦ congrFun (hR j hj) z
  have hl := h₁.add h₁.euler
  have hc : AgreeAt z m c c := fun _ _ ↦ rfl
  have hRN : AgreeAt z m (nabla d (tail s.T)) (nabla d (tail t.T)) := by
    intro k hk
    simp only [nabla, coeff_mk, hR _ hk]
  have hr := hRN.sub (hc.mul h₁)
  have hn : AgreeAt z (m+1) (nabla d s.Z) (nabla d t.Z) := by
    intro k hk
    simp only [nabla, coeff_mk, hZ _ hk]
  have hnm := hn.mono (Nat.le_succ m)
  have hz : AgreeAt z (m+1) s.Z t.Z := fun j hj ↦ congrFun (hZ j hj) z
  have hm' := Nat.lt_succ_self m
  rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm,
    coeff_mul_diff hl hnm, coeff_mul_diff hr (hz.euler.mono (Nat.le_succ m)), s.nabla_base,
    hn m hm', hz.euler m hm'] at he
  simp only [map_add, Pi.add_apply, sub_self, mul_zero, add_zero, mul_one, coeff_euler,
    Pi.mul_apply, Pi.natCast_apply, Nat.cast_zero, Pi.zero_apply, zero_mul, sub_zero, tail, coeff_mk] at he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (m : ℂ) * (coeff (m+1) s.T z - coeff (m+1) t.T z) = 0 by
    linear_combination he)).resolve_left
  exact_mod_cast hm.ne'

theorem agree_jets {ss : List ℚ} (hs : IsSlopeList d μ m ss)
    (ht : IsSlopeList d ν m ss) :
    JetEq (m+1) (thetaPotential s.c) (thetaPotential t.c) ∧
      JetEq (m+1) s.Z t.Z ∧ JetEq (m+2) s.T t.T := by
  induction m generalizing ss with
  | zero =>
    refine ⟨(eqBelow_one_iff _ _).mpr ?_, (eqBelow_one_iff _ _).mpr ?_, fun j hj ↦ ?_⟩
    · rw [coeff_zero_thetaPotential, coeff_zero_thetaPotential]
    · exact funext fun z ↦ (s.base z).trans (t.base z).symm
    · interval_cases j
      · rw [s.normal_zero,t.normal_zero]
      · rw [s.normal_one,t.normal_one]
  | succ k ih =>
    classical
    obtain ⟨ha,hz,ht'⟩ := ih (hs.filter_hitsDegree (Nat.le_succ k))
      (ht.filter_hitsDegree (Nat.le_succ k))
    have hD := s.kernel_difference t (m := k+1)
    have hB (z : ℂ) : normalNabla d (k+1) (coeff (k+1) (thetaPotential (s.c - t.c))) z = 0 := by
      rw [← coeff_nabla, nabla_thetaPotential, map_zero]
      rfl
    have H := harmonic_exact_zero (p := coeff (k+1) s.Z - coeff (k+1) t.Z) (Nat.succ_pos k)
      (((s.smoothZ _).sub (t.smoothZ _)).of_le (by simp))
      ((smooth_thetaPotential (s.c - t.c) (k+1)).of_le (by simp))
      (s.base_difference_deck t hs ht (Nat.succ_pos k) hz ht')
      (fun l z ↦ by
        have e := congrFun (congrArg (coeff (k+1)) (deckPull_thetaPotential (s.c-t.c) l)) z
        simpa only [deckPull, coeff_mk] using e)
      (fun z ↦ by rw [thetaPotential_sub, map_sub]; exact hD z ha hz) hB
    rw [thetaPotential_sub, map_sub, sub_eq_zero, sub_eq_zero] at H
    have advance {F G : Series} {j : ℕ} (e : JetEq j F G) (hj : coeff j F = coeff j G) :
        JetEq (j+1) F G := by
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | ilt
      · exact hj
      · exact e i ilt
    have hZ := advance hz H.1
    exact ⟨advance ha H.2, hZ, advance ht' (s.fiber_step t (Nat.succ_pos k) hZ ht')⟩

theorem unique (s t : HarmonicChart h μ) : s = t := by
  have he (m : ℕ) : JetEq (m+1) (thetaPotential s.c) (thetaPotential t.c) ∧
      JetEq (m+1) s.Z t.Z ∧ JetEq (m+2) s.T t.T := by
    obtain ⟨ss,hs⟩ := exists_isSlopeList d μ m
    exact s.agree_jets t hs hs
  have hc : s.c = t.c := funext fun m ↦
    thetaPotential_injective_at _ _ ((he m).1 m (Nat.lt_succ_self _))
  have hz : s.Z = t.Z := PowerSeries.ext fun m ↦ (he m).2.1 m (Nat.lt_succ_self _)
  have ht : s.T = t.T := PowerSeries.ext fun m ↦ (he m).2.2 m (by omega)
  cases s
  cases t
  cases hc
  cases hz
  cases ht
  rfl

end HarmonicChart
end FormalNeighborhoods
