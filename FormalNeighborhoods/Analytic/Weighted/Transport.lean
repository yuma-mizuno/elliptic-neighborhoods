module

public import FormalNeighborhoods.Analytic.Equation.Volume.Algebra
public import FormalNeighborhoods.Theta.Cubic.FirstOrder
public import FormalNeighborhoods.Polar.Tower
import TauCeti.Analysis.Complex.Theta.Vanishing
import FormalNeighborhoods.Naturality.Pole.Jet

/-!
# Weighted relations in standard wall coordinates

Normalizing a deck chart sends covariant weighted generators to pole numerators and transports
their weighted relations. Lifts of the theta generators then generate the pole numerator space
in each weight.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries WallConstantTerm

variable {d : Data} {r k : ℕ} {h : Walls d} {μ : ℝ}

private theorem ChartMap.act_pow_entire (B : ChartMap) {F : Series} (eF : Entire F) (n : ℕ) :
    B.act (F ^ n) = B.act F ^ n := by
  induction n with
  | zero => simp [B.act_one]
  | succ n ih => rw [pow_succ,B.act_mul (eF.power n) eF,ih,pow_succ]

private theorem ChartMap.act_aeval (B : ChartMap) {ι : Type*} (F : ι → Series)
    (hF : ∀ i, Entire (F i)) (p : MvPolynomial ι ℂ) :
    B.act (MvPolynomial.aeval F p) = MvPolynomial.aeval (fun i ↦ B.act (F i)) p :=
  Series.pull_aeval_entire (coeff_zero_X_mul _) F hF p

/-- Normalize a homogeneous equation presentation together with its entire coordinate lifts. -/
theorem Normalizes.transport_weighted {G B : ChartMap} {u : Series}
    (hB : Normalizes G u 1 h μ B) (D : ThetaCone d r k)
    {L : Fin r → Series} (eL : ∀ i, Entire (L i)) (pL : ∀ i, PeriodicSeries (L i))
    (hL : ∀ i, coeff 0 (L i) = D.x i) (hG : ∀ i, G.act (L i) = G.R ^ D.w i * L i)
    {E : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (he : ∀ j, (E j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hE : ∀ j, poleNumeratorEval L (E j) = 0) :
    ∃ Y : Fin r → Series, (∀ i, coeff 0 (Y i) = D.x i ∧ IsPoleNumerator h μ (D.w i) (Y i)) ∧
      ∀ j, poleNumeratorEval Y (E j) = 0 := by
  let S := standardChart h μ
  have eBZ := hB.1
  have eBR := hB.2.1
  have pBZ := hB.2.2.1
  have pBR := hB.2.2.2.1
  have hBZ := hB.2.2.2.2.1
  have hBR : coeff 0 B.R = 1 := hB.2.2.2.2.2.1
  have eSZ := (standardChart_regular h μ).1
  have eSR := (standardChart_regular h μ).2.1
  have hBS := hB.compose_equation
  have hY (i : Fin r) : ∃ U, Entire U ∧ PeriodicSeries U ∧ B.act U = B.R ^ D.w i * L i :=
    B.exists_periodic_entire_act_eq eBZ eBR pBZ pBR hBZ hBR
      ((eBR.power _).mul (eL i)) ((pBR.power _).mul (pL i))
  choose Y eY pY hB_Y using hY
  refine ⟨Y,fun i ↦ ⟨?_,?_⟩,?_⟩
  · funext z
    have hh := congrArg (fun F : Series ↦ coeff 0 F z) (hB_Y i)
    change coeff 0 (Series.pull B.Z (X*B.R) (Y i)) z = _ at hh
    have hQ : coeff 0 (B.R ^ D.w i * L i) = D.x i := by
      rw [coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,
        ← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,hBR,hL,one_pow,one_mul]
    rw [Series.coeff_zero_pull,hBZ,hQ] at hh
    exact hh
  · apply isPoleNumerator_of_act_eq h μ _ _ (eY i) (pY i)
    change S.act (Y i) = S.R ^ D.w i * Y i
    apply ChartMap.act_injective_on_entire_base_one hBZ hBR (S.act_entire eSZ eSR (eY i))
      ((eSR.power _).mul (eY i))
    rw [← ChartMap.compose_act eSZ eSR (eY i),← hBS,ChartMap.compose_act eBZ eBR (eY i),hB_Y,
      G.act_mul (eBR.power _) (eL i),G.act_pow_entire eBR,hG,
      B.act_mul (eSR.power _) (eY i),B.act_pow_entire eSR,hB_Y,
      ← mul_assoc,← mul_assoc,← mul_pow,← mul_pow]
    have hR : G.R * G.act B.R = B.R * B.act S.R := congrArg ChartMap.R hBS
    rw [mul_comm (G.act B.R),hR,mul_comm B.R]
  · intro j
    let F (i : Unit ⊕ Fin r) := Sum.elim (fun _ ↦ X) Y i
    let K (i : Unit ⊕ Fin r) := Sum.elim (fun _ ↦ X) L i
    have eF (i : Unit ⊕ Fin r) : Entire (F i) := by
      cases i with
      | inl l => exact Entire.X
      | inr i => exact eY i
    change MvPolynomial.aeval F (E j) = 0
    apply ChartMap.act_injective_on_entire_base_one hBZ hBR
      (Entire.aeval_polynomial F eF _) Entire.zero
    rw [B.act_aeval F eF]
    have hh : (fun i ↦ B.act (F i)) = fun i ↦ B.R ^ coneWeights D.w i * K i := by
      funext i
      cases i with
      | inl l =>
        change B.act X = B.R ^ 1 * X
        rw [B.act_transverse,pow_one,mul_comm]
      | inr i => exact hB_Y i
    rw [hh,aeval_weighted_scale (he j),show MvPolynomial.aeval K (E j) = 0 from hE j,mul_zero,
      ChartMap.act,Series.pull_zero]

theorem rename_weighted {ι κ : Type*} {w : κ → ℕ} {f : ι → κ}
    (hf : Function.Injective f) {p : MvPolynomial ι ℂ} {m : ℕ}
    (hp : p.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f p).IsWeightedHomogeneous w m := by
  classical
  intro a ha
  have hmem := MvPolynomial.mem_support_iff.mpr ha
  rw [MvPolynomial.support_rename_of_injective hf] at hmem
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hmem
  have hh := hp (MvPolynomial.mem_support_iff.mp hn)
  convert hh using 1
  unfold Finsupp.weight
  simp

private theorem IsPoleNumerator.coeff_zero_mem {F : Series} {m : ℕ}
    (hF : IsPoleNumerator h μ m F) : coeff 0 F ∈ ThetaPiece d m := by
  apply thetaPiece_mem_iff.mpr
  constructor
  · exact fun z ↦ (hF.1 0 z).differentiableAt
  · have hh (z : ℂ) : coeff 0 F (z+d.τ) = d.factor (0,1) z ^ m * coeff 0 F z := by
      have he := congrArg (fun P : Series ↦ coeff 0 P z) hF.act_eq
      have hQ : coeff 0 ((standardChart h μ).R ^ m * F) =
          d.factor (0,1) ^ m * coeff 0 F := by
        rw [coeff_zero_eq_constantCoeff_apply,map_mul,map_pow, ← coeff_zero_eq_constantCoeff_apply,
          ← coeff_zero_eq_constantCoeff_apply,(standardChart_leading h μ).2]
      rw [ChartMap.act,Series.coeff_zero_pull,(standardChart_leading h μ).1,hQ] at he
      exact he
    have hθ : coeff 0 F ∈ ThetaPiece d m := by
      apply TauCeti.mem_thetaSections_iff.mpr
      refine ⟨fun z ↦ (hF.1 0 z).differentiableAt, fun z ↦ by simpa using hF.2.1 0 z, fun z ↦ ?_⟩
      rw [hh]
      congr 1
      rw [Data.factor,TauCeti.thetaFactor_zero_one,← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    exact (thetaPiece_mem_iff.mp hθ).2

theorem IsPoleNumerator.zero_of_weight_zero {F : Series}
    (hF : IsPoleNumerator h μ 0 F) (h₀ : coeff 0 F = 0) : F = 0 := by
  apply PowerSeries.ext
  intro m
  simp only [map_zero]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact h₀
    obtain ⟨ss,hs⟩ := exists_isSlopeList d μ m
    have e : AgreeBelow m F 0 := fun j hj ↦ (ih j hj).trans (map_zero _).symm
    apply negative_theta_zero (d := d) hm (fun z ↦ (hF.1 m z).differentiableAt) (hF.2.1 m)
    intro z
    have he := poleStandardStep_coeff_sub_of_agree h ss 0 hm e z
    have hz : poleStandardStep h ss 0 0 = 0 := by
      have hh := poleStandardStep_scalar h ss 0
      change poleStandardStep h ss 0 (C (0 : ℂ → ℂ)) = C 0 at hh
      simpa only [map_zero] using hh
    rw [PowerSeries.jet_eq_jet_iff.mp (hF.2.2 m ss hs) m (Nat.lt_succ_self _),hz] at he
    simpa using he

namespace ThetaCone

private theorem eval_poleNumerator (D : ThetaCone d r k) {Y : Fin r → Series}
    (hY : ∀ i, IsPoleNumerator h μ (D.w i) (Y i)) {p : MvPolynomial (Unit ⊕ Fin r) ℂ} {m : ℕ}
    (hp : p.IsWeightedHomogeneous (coneWeights D.w) m) :
    IsPoleNumerator h μ m (poleNumeratorEval Y p) := by
  let S := standardChart h μ
  let F : Unit ⊕ Fin r → Series := Sum.elim (fun _ ↦ X) Y
  have eF (l : Unit ⊕ Fin r) : Entire (F l) := by
    cases l with
    | inl l => exact Entire.X
    | inr i => exact (hY i).1
  have pF (l : Unit ⊕ Fin r) : PeriodicSeries (F l) := by
    cases l with
    | inl l => exact PeriodicSeries.X
    | inr i => exact (hY i).2.1
  apply isPoleNumerator_of_act_eq _ _ _ _ (Entire.aeval_polynomial F eF p)
    (PeriodicSeries.aeval_polynomial F pF p)
  change S.act (MvPolynomial.aeval F p) = S.R ^ m * MvPolynomial.aeval F p
  rw [S.act_aeval F eF]
  have he : (fun l ↦ S.act (F l)) = fun l ↦ S.R ^ coneWeights D.w l * F l := by
    funext l
    cases l with
    | inl l => change S.act X = S.R ^ 1 * X; rw [S.act_transverse,pow_one,mul_comm]
    | inr i => exact (hY i).act_eq
  rw [he,aeval_weighted_scale hp]

/-- Lifts of the theta generators span the pole numerator space by homogeneous polynomial evaluation
in each weight. -/
theorem image_eq_of_poleNumerators (D : ThetaCone d r k) {Y : Fin r → Series}
    (hY : ∀ i, coeff 0 (Y i) = D.x i ∧ IsPoleNumerator h μ (D.w i) (Y i)) (m : ℕ) :
    poleNumeratorEval Y '' (MvPolynomial.weightedHomogeneousSubmodule ℂ (coneWeights D.w) m : Set _) =
      {F | IsPoleNumerator h μ m F} := by
  ext F
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact D.eval_poleNumerator (fun i ↦ (hY i).2) hp
  · intro hF
    induction m generalizing F with
    | zero =>
      obtain ⟨a,ha⟩ := (TauCeti.mem_thetaSections_zero_iff_const (α := 0) (β := 0) d.hτ.ne' ⟨0,by simp⟩
        ⟨0,by simp⟩).mp (by simpa only [ThetaPiece,Nat.mul_zero] using hF.coeff_zero_mem)
      let p : MvPolynomial (Unit ⊕ Fin r) ℂ := MvPolynomial.C a
      have hp := MvPolynomial.isWeightedHomogeneous_C (coneWeights D.w) a
      have hP := D.eval_poleNumerator (fun i ↦ (hY i).2) hp
      have hZero : coeff 0 (F - poleNumeratorEval Y p) = 0 := by
        rw [map_sub,ha]
        change _ - coeff 0 (MvPolynomial.aeval _ (MvPolynomial.C a)) = 0
        rw [MvPolynomial.aeval_C,PowerSeries.algebraMap_apply,coeff_zero_C]
        exact sub_self _
      exact ⟨p,hp,(sub_eq_zero.mp ((hF.sub hP).zero_of_weight_zero hZero)).symm⟩
    | succ m ih =>
      obtain ⟨p,hp,he⟩ := (D.presentation.2 (m+1)).ge hF.coeff_zero_mem
      let p' : MvPolynomial (Unit ⊕ Fin r) ℂ := MvPolynomial.rename Sum.inr p
      have hp' : p'.IsWeightedHomogeneous (coneWeights D.w) (m+1) :=
        rename_weighted Sum.inr_injective hp
      have hP := D.eval_poleNumerator (fun i ↦ (hY i).2) hp'
      have he' : coeff 0 (poleNumeratorEval Y p') = coeff 0 F := by
        change coeff 0 (MvPolynomial.aeval (Sum.elim (fun _ ↦ X) Y) (MvPolynomial.rename Sum.inr p)) = _
        rw [MvPolynomial.aeval_rename,coeff_zero_polyEval]
        have hh : (fun i ↦ coeff 0 ((Sum.elim (fun _ : Unit ↦ X) Y ∘ Sum.inr) i)) = D.x :=
          funext fun i ↦ (hY i).1
        rw [hh]
        exact he
      have h₀ : coeff 0 (F-poleNumeratorEval Y p') = 0 := by rw [map_sub,he',sub_self]
      obtain ⟨q,hq,hqF⟩ := ih _ ((hF.sub hP).tail h₀)
      have hq' : q.IsWeightedHomogeneous (coneWeights D.w) m := hq
      have hX : (MvPolynomial.X (Sum.inl ()) : MvPolynomial (Unit ⊕ Fin r) ℂ).IsWeightedHomogeneous
          (coneWeights D.w) 1 := MvPolynomial.isWeightedHomogeneous_X _ _ _
      refine ⟨p' + q * MvPolynomial.X (Sum.inl ()), hp'.add (hq'.mul hX), ?_⟩
      rw [map_add,map_mul,show poleNumeratorEval Y (MvPolynomial.X (Sum.inl ())) = X from
        MvPolynomial.eval₂Hom_X' _ _ _,hqF]
      change poleNumeratorEval Y p' + Series.tail (F-poleNumeratorEval Y p') * X = F
      rw [mul_comm _ X,x_mul_tail_of_zero h₀]
      ring

end ThetaCone
end FormalNeighborhoods
