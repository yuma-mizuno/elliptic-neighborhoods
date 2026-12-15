module

public import EllipticNeighborhoods.Projection.WallChange
import Mathlib.RingTheory.PowerSeries.Inverse

/-! The meromorphic standard expansion is fixed by the finite wall monodromy. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {h : Walls d} {μ : ℝ} {m : ℕ}

def bareNormal (d : Data) : Series := C (d.factor (0,1))

private theorem analytic_factor_shift (d : Data) (l : ℤ × ℤ) (z : ℂ) :
    AnalyticAt ℂ (d.factor l) z := by
  unfold Data.factor
  simp_rw [TauCeti.thetaFactor_def]
  fun_prop

/-- The bare deck action on the numerator of a meromorphic series of pole bound m. -/
def poleDeck (d : Data) (m : ℕ) (F : Series) : Series :=
  PowerSeries.mk fun k z ↦ d.factor (0,1) z ^ k * (d.factor (0,1) z)⁻¹ ^ m * coeff k F (z+d.τ)

theorem entire_poleDeck (d : Data) (m : ℕ) {F : Series} (hF : Entire F) :
    Entire (poleDeck d m F) := by
  intro k z
  rw [poleDeck, coeff_mk]
  have ha := analytic_factor_shift d (0,1) z
  have hn : d.factor (0,1) z ≠ 0 := by simp [Data.factor, TauCeti.thetaFactor_def]
  exact ((ha.pow k).mul ((ha.inv hn).pow m)).mul
    ((hF k (z+d.τ)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl)

theorem deck_clear (d : Data) (m : ℕ) (F : Series) :
    bareNormal d ^ m * poleDeck d m F = deckPull d (0,1) F := by
  rw [bareNormal, ← map_pow]
  ext k z
  rw [coeff_C_mul, Pi.mul_apply, Pi.pow_apply, poleDeck, deckPull, coeff_mk, coeff_mk]
  simp only [Data.shift, Int.cast_zero, add_zero, Int.cast_one, one_mul]
  have hn : d.factor (0,1) z ≠ 0 := by simp [Data.factor, TauCeti.thetaFactor_def]
  have he : d.factor (0,1) z ^ m * (d.factor (0,1) z)⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hn, one_pow]
  calc
    _ = (d.factor (0,1) z ^ m * (d.factor (0,1) z)⁻¹ ^ m) *
        (d.factor (0,1) z ^ k * coeff k F (z+d.τ)) := by ac_rfl
    _ = _ := by rw [he, one_mul]

theorem bareNormal_X (d : Data) : X * bareNormal d = deckPull d (0,1) X := by
  ext j z
  cases j with
  | zero => simp [deckPull]
  | succ k =>
    rw [coeff_succ_X_mul, deckPull, coeff_mk, coeff_X]
    by_cases h : k = 0
    · subst k
      simp [bareNormal]
    · simp [h, bareNormal, coeff_C]

/-- The wall monodromy on pole-bounded Laurent series, expressed in the numerator. -/
def poleStandardStep (h : Walls d) (ss : List ℚ) (m : ℕ) (F : Series) : Series :=
  poleProduct h ss m (poleDeck d m F)

theorem poleStandardStep_clear (h : Walls d) (ss : List ℚ) (m : ℕ) {F : Series}
    (hF : Entire F) :
    (standardStep h ss X)^m * poleStandardStep h ss m F = X^m * standardStep h ss F := by
  have hD (G : Series) : standardStep h ss G = wallProduct h ss (deckPull d (0,1) G) := by
    unfold standardStep wallProduct
    congr 1
    ext k z
    simp [deckPull, Data.shift]
  have hN : Entire (bareNormal d) := by
    intro k z
    rw [bareNormal, coeff_C]
    split_ifs
    · exact analytic_factor_shift d (0,1) z
    · exact analyticAt_const
  rw [hD, hD, ← bareNormal_X, ← deck_clear d m F, poleStandardStep]
  let X' : entireSeries := ⟨X, entire_X⟩
  let N' : entireSeries := ⟨bareNormal d, hN⟩
  let P' : entireSeries := ⟨poleDeck d m F, entire_poleDeck d m hF⟩
  have hmul : wallProduct h ss (X * bareNormal d) =
      wallProduct h ss X * wallProduct h ss (bareNormal d) := by
    change wallProduct h ss (X' * N').val = wallProduct h ss X'.val * wallProduct h ss N'.val
    rw [← wallProductAlgHom_apply h ss (X'*N'), map_mul, Subalgebra.coe_mul,
      wallProductAlgHom_apply, wallProductAlgHom_apply]
  have he : wallProduct h ss (bareNormal d ^ m * poleDeck d m F) =
      (wallProduct h ss (bareNormal d))^m * wallProduct h ss (poleDeck d m F) := by
    change wallProduct h ss (N'^m * P').val = (wallProduct h ss N'.val)^m * wallProduct h ss P'.val
    rw [← wallProductAlgHom_apply h ss (N'^m * P'), map_mul, map_pow, Subalgebra.coe_mul,
      Subalgebra.coe_pow, wallProductAlgHom_apply, wallProductAlgHom_apply]
  rw [hmul, he, mul_pow, mul_assoc, mul_comm ((wallProduct h ss (bareNormal d))^m),
    ← mul_assoc, poleProduct_clear h ss m (entire_poleDeck d m hF)]
  ac_rfl

private theorem agreeBelow_evaluate {N : ℕ} {z : ℂ} {F G : Series} :
    AgreeBelow z N F G ↔ EqBelow N (evaluate z F) (evaluate z G) := by
  simp only [AgreeBelow, EqBelow, coeff_evaluate]

private theorem chart_agree_injective {B : ChartMap} {U : Set ℂ} {N : ℕ}
    (ho : IsOpen U) (hB : ∀ z ∈ U, coeff 0 B.Z z = z)
    (hV : ∀ z ∈ U, coeff 1 ((X : Series) * B.R) z ≠ 0)
    {F G : Series} (hF : Entire F) (hG : Entire G)
    (he : ∀ z ∈ U, AgreeBelow z N (B.act F) (B.act G)) :
    ∀ z ∈ U, AgreeBelow z N F G := by
  have hh (j : ℕ) (hj : j < N) : ∀ z ∈ U, coeff j F z = coeff j G z := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro z hz
      have ha := pull_add_at (Z := B.Z) (V := X * B.R) (F := F-G) (G := G) (z := z)
        (fun k ↦ (hF k _).sub (hG k _)) (fun k ↦ hG k _) j
      rw [sub_add_cancel, map_add, Pi.add_apply,
        show coeff j (pull B.Z (X * B.R) F) z = coeff j (pull B.Z (X * B.R) G) z from he z hz j hj,
        eq_comm, add_eq_right] at ha
      have hvan (k : ℕ) (hk : k < j) : coeff k (F-G) =ᶠ[𝓝 (coeff 0 B.Z z)] 0 := by
        rw [hB z hz, map_sub]
        exact (ho.eventually_mem hz).mono fun w hw ↦ by
          simp only [Pi.sub_apply, ih k hk (hk.trans hj) w hw, sub_self, Pi.zero_apply]
      rw [coeff_pull_of_vanish (by simp) _ hvan, hB z hz, map_sub, Pi.sub_apply] at ha
      exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right (pow_ne_zero _ (hV z hz)))
  exact fun z hz j hj ↦ hh j hj z hz

private theorem standard_transition_agree {B : g.Chart → ChartMap} (b : Adapted g Ω B)
    {N : ℕ} (ss : List ℚ) (i j : g.Chart) {z : ℂ} (hi : z ∈ i.U)
    (hj : d.shift (0,1) z ∈ j.U)
    (hZ : agreesThrough N z (i.transfer j (B j).Z) ((B i).act (standardStep h ss Series.base)))
    (hT : agreesThrough N z (i.transfer j (X * (B j).R)) ((B i).act (standardStep h ss X)))
    {F : Series} (hF : Entire F) :
    AgreeBelow z (N+1) (i.transfer j ((B j).act F)) ((B i).act (standardStep h ss F)) := by
  have o : Overlap i j z (d.shift (0,1) z) := ⟨hi,hj,d.proj_shift _ _⟩
  have hc := pull_comp_at (Z := (B j).Z) (V := X * (B j).R) (F := F)
    (Z' := i.transZ j) (V' := i.transT j) (z := z)
    (by rw [o.Z0]; exact b.analytic_Z j hj) (by rw [o.Z0]; exact b.analytic_T j hj)
    (by rw [ChartMap.coeff_zero_normal]) o.T0.eq_of_nhds (fun k ↦ hF k _)
  have he := pull_comp_at (Z := standardStep h ss Series.base) (V := standardStep h ss X)
    (Z' := (B i).Z) (V' := X * (B i).R) (F := F) (z := z)
    (fun k ↦ entire_standardStep h ss entire_base k _) (fun k ↦ entire_standardStep h ss entire_X k _)
    (Eventually.of_forall fun w ↦ by simp [coeff_zero_standardStep]) (by simp) (fun k ↦ hF k _)
  intro k hk
  change coeff k (pull (i.transZ j) (i.transT j) (pull (B j).Z (X*(B j).R) F)) z =
    coeff k (pull (B i).Z (X * (B i).R) (standardStep h ss F)) z
  rw [hc k, standardStep_substitution h ss hF, he k]
  exact AgreeBelow.pull (m := N+1) (by omega)
    (fun p hp ↦ hZ p (Nat.lt_succ_iff.mp hp)) (fun p hp ↦ hT p (Nat.lt_succ_iff.mp hp)) F k hk

set_option maxHeartbeats 600000 in
theorem expansion_clear_monodromy {a : Am g.S m} {F : Series}
    (hΩ : Normalized g Ω) (hF : StandardExpansion g Ω h μ a F) (N : ℕ) :
    ∃ ss : List ℚ, IsSlopeList d μ N ss ∧
      EqBelow (N+1) ((standardStep h ss X)^m * onLog F)
        (X^m * standardStep h ss (onLog F)) := by
  have hE := entire_onLog hF.1
  obtain ⟨B,hB,_⟩ := hF.2.2
  obtain ⟨f,hf,hdata⟩ := a.property
  obtain ⟨ss,hs,hstep⟩ := hB.2 N
  refine ⟨ss,hs,?_⟩
  let L := (standardStep h ss X)^m * onLog F
  let R := X^m * standardStep h ss (onLog F)
  have hL : Entire L := (entireSeries.pow_mem (entire_standardStep h ss entire_X) m).mul hE
  have hR : Entire R := (entireSeries.pow_mem entire_X m).mul (entire_standardStep h ss hE)
  intro k hk
  funext z
  obtain ⟨i, hi⟩ := patch_cover g.S z
  have hb (w : ℂ) (hw : w ∈ i.U) : coeff 1 ((X : Series) * (B i).R) w ≠ 0 := by
    rw [hB.1.T1 i hw]
    exact inv_ne_zero (conormal_ne g i hw)
  have he : ∀ w ∈ i.U, AgreeBelow w (N+1) ((B i).act L) ((B i).act R) := by
    intro w hw
    let w' := d.shift (0,1) w
    obtain ⟨j, hj⟩ := patch_cover g.S w'
    have hts := hstep i j 0 1 w hw hj
    have htsZ : agreesThrough N w (i.transfer j (B j).Z) ((B i).act (standardStep h ss Series.base)) := by
      simpa only [Function.iterate_one, Int.cast_zero, show (C (fun _ : ℂ ↦ (0 : ℂ)) : Series) = 0 from
        map_zero C, add_zero] using hts.1
    have htsT : agreesThrough N w (i.transfer j (X*(B j).R)) ((B i).act (standardStep h ss X)) := by
      simpa only [Function.iterate_one] using hts.2
    have htsF := standard_transition_agree hB.1 ss i j hw hj htsZ htsT hE
    let P := evaluate w
    let o : Overlap i j w w' := ⟨hw,hj,d.proj_shift _ _⟩
    let t := pullHom (i.transZ j) (i.transT j) w o.T0.eq_of_nhds
    let e := pullHom (B i).Z (X * (B i).R) w (by simp)
    obtain ⟨u,hu⟩ := hdata i
    obtain ⟨v,hv⟩ := hdata j
    have hu' := hF.chart_eq hΩ hB i ⟨f,hf,hu⟩
    have hv' := hF.chart_eq hΩ hB j ⟨f,hf,hv⟩
    have eqL : P ((B i).act L) = (P ((B i).act (standardStep h ss X)))^m *
        P ((B i).act (onLog F)) := by
      let S : coeffsAnalytic (coeff 0 (B i).Z w) := ⟨standardStep h ss X, fun k ↦ entire_standardStep h ss entire_X k _⟩
      let E : coeffsAnalytic (coeff 0 (B i).Z w) := ⟨onLog F, fun k ↦ hE k _⟩
      change e (S^m * E) = (e S)^m * e E
      rw [map_mul, map_pow]
    have eqR : P ((B i).act R) = (P (X * (B i).R))^m *
        P ((B i).act (standardStep h ss (onLog F))) := by
      unfold R ChartMap.act
      rw [pull_mul_entire _ _ (ChartMap.coeff_zero_normal (B i)) (entireSeries.pow_mem entire_X m)
        (entire_standardStep h ss hE), pull_pow_X _ _ (ChartMap.coeff_zero_normal (B i)), map_mul, map_pow]
    have eA : EqBelow (N+1) (P ((B i).act (standardStep h ss X)))
        (P (i.transfer j (X*(B j).R))) :=
      fun k hk ↦ by
        change coeff k (evaluate w _) = coeff k (evaluate w _)
        rw [coeff_evaluate, coeff_evaluate]
        exact (htsT k (Nat.lt_succ_iff.mp hk)).symm
    have eB : EqBelow (N+1) (P ((B i).act (standardStep h ss (onLog F))))
        (P (i.transfer j ((B j).act (onLog F)))) := by
      intro k hk
      change coeff k (evaluate w _) = coeff k (evaluate w _)
      rw [coeff_evaluate, coeff_evaluate]
      exact (htsF k hk).symm
    have hru : P ((B i).act (onLog F)) = P ((B i).R^m * jet u) := evaluate_eq_iff.mpr (hu' w hw)
    have hrv : P (i.transfer j ((B j).act (onLog F))) =
        P (i.transfer j ((B j).R^m * jet v)) := by
      change evaluate w (pull (i.transZ j) (i.transT j) ((B j).act (onLog F))) =
        evaluate w (pull (i.transZ j) (i.transT j) ((B j).R^m * jet v))
      apply Near.pull (Z := i.transZ j)
      intro k
      rw [o.Z0]
      exact (j.U.isOpen.eventually_mem hj).mono fun x hx ↦ hv' x hx k
    have hQ : (P (i.transfer j (X * (B j).R))) ^ m * P ((B i).R^m * jet u) =
        (P (X * (B i).R))^m * P (i.transfer j ((B j).R^m * jet v)) := by
      let Rj : coeffsAnalytic (coeff 0 (i.transZ j) w) :=
        ⟨(B j).R, by rw [o.Z0]; exact hB.1.analytic_R j hj⟩
      let Vj : coeffsAnalytic (coeff 0 (i.transZ j) w) :=
        ⟨jet v, by rw [o.Z0]; exact jet_analytic (hv.1 _ ⟨hj,rfl⟩)⟩
      have hNum := evaluate_clears_transition_mul hw hj hu hv
      let Xj : coeffsAnalytic (coeff 0 (i.transZ j) w) := ⟨X, fun k ↦ entire_X k _⟩
      have hx : P (X : Series) = X := map_X _
      have h₁ : P (i.transfer j (X * (B j).R)) = t (Xj*Rj) := rfl
      have h₂ : P (i.transfer j ((B j).R^m * jet v)) = t (Rj^m * Vj) := rfl
      have h₃ : (X : ℂ⟦X⟧)^m * t Vj = (t Xj)^m * P (jet u) := hNum
      rw [h₁, h₂]
      rw [map_mul, mul_pow, map_mul, map_pow, map_mul, hx, mul_pow, map_mul, map_pow]
      linear_combination -(t Rj)^m * (P (B i).R)^m * h₃
    apply agreeBelow_evaluate.mpr
    rw [hrv] at eB
    rw [eqL, eqR, hru]
    exact (((eA.pow m).mul (EqBelow.refl _)).trans (hQ ▸ EqBelow.refl _)).trans
      ((EqBelow.refl _).mul eB.symm)
  exact chart_agree_injective i.U.isOpen
    (fun _ hw ↦ hB.1.Z0 i hw) hb hL hR he z hi k hk

/-- A meromorphic germ's standard expansion is fixed by the wall monodromy in
every degree that can contribute to its residue pairing. -/
theorem StandardExpansion.monodromy (hΩ : Normalized g Ω) {a : Am g.S m} {F : Series}
    (hF : StandardExpansion g Ω h μ a F) {ss : List ℚ} (hs : IsSlopeList d μ m ss) :
    EqBelow (m+1) (poleStandardStep h ss m (onLog F)) (onLog F) := by
  obtain ⟨tt, ht, he⟩ := expansion_clear_monodromy hΩ hF (2*m)
  rw [← poleStandardStep_clear h tt m (entire_onLog hF.1)] at he
  let T := standardStep h tt (X : Series)
  let R := tail T
  have hT : X * R = T := by
    apply normal_tail_eq
    funext w
    simp [T, coeff_zero_standardStep]
  have he' : EqBelow (m+1) (R^m * onLog F) (R^m * poleStandardStep h tt m (onLog F)) := by
    intro k hk
    have hh := he (k+m) (by omega)
    change coeff (k+m) (T^m * onLog F) = coeff (k+m) (T^m * poleStandardStep h tt m (onLog F)) at hh
    rw [← hT, mul_pow, mul_assoc, mul_assoc, coeff_X_pow_mul, coeff_X_pow_mul] at hh
    exact hh
  have hR : IsUnit (R^m) := by
    apply IsUnit.pow
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_tail]
    rw [show coeff 1 T = d.factor (0,1) from funext (standardStep_X_one h tt)]
    refine ⟨⟨d.factor (0,1), fun z ↦ (d.factor (0,1) z)⁻¹, ?_, ?_⟩, rfl⟩
    · funext z
      exact mul_inv_cancel₀ (by simp [Data.factor, TauCeti.thetaFactor_def])
    · funext z
      exact inv_mul_cancel₀ (by simp [Data.factor, TauCeti.thetaFactor_def])
  have hcmp : EqBelow (m+1) (poleStandardStep h ss m (onLog F)) (poleStandardStep h tt m (onLog F)) := by
    unfold poleStandardStep
    apply poleProduct_eqBelow_of_active_mem h m hs.1 ht.1
    intro s ha
    obtain ⟨k,hk,hkm,j,hj⟩ := ha
    rw [hs.2, ht.2]
    exact ⟨fun h ↦ ⟨h.1,h.2.1, k,hk,by omega,j,hj⟩,
      fun h ↦ ⟨h.1,h.2.1, k,hk,by omega,j,hj⟩⟩
  exact hcmp.trans (eqBelow_mul_unit_cancel hR he').symm

end EllipticNeighborhoods
