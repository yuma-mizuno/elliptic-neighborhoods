module

public import FormalNeighborhoods.DegreeNine.Finite.Polar.Correction
import FormalNeighborhoods.DegreeNine.Cusp.TestBounds

/-!
# Precision of finite polar lifts

The finite polar numerator and its deck representative agree mode by mode
with the corresponding Laurent series. Their coefficient budgets depend on
transverse height.
-/

@[expose] public section
noncomputable section
namespace DegreeNine.Finite

theorem Jet.row_eq_poly (U : Jet) (j : ℕ) (p : ℤ) : U.row j p = U.poly j p := by
  induction U with
  | nil => rfl
  | cons t U ih =>
    rcases t with ⟨⟨k,q⟩,P⟩
    by_cases h : k = j <;> simp [Jet.row,Jet.poly,h,Prod.mk.injEq] at ih ⊢ <;> rw [ih]

/-- The precision and cusp-order bounds required of the finite ordered wall action in polar
lifting. -/
def WallProductPrecision (m : ℕ) (wQ : ℕ → ℤ → CuspSeries)
    (wallProduct : ℕ → ℕ → Jet → Jet) : Prop :=
  ∀ a N, N ≤ m → ∀ {U : Jet} {V : ℕ → ℤ → CuspSeries},
    CuspJetLower N 1215 V → CuspJetApprox m N U.series V →
      CuspJetLower N 1215 (cuspWallProduct 1080 wQ a N V) ∧
      CuspJetApprox m N (wallProduct a N U).series (cuspWallProduct 1080 wQ a N V)

private theorem replacement_precision {m a : ℕ} (hm : 2 ≤ m) (hM : m ≤ 5) (ha : 0 < a) (haM : a < m)
    {U : ℕ → ℤ → CuspSeries} (hU : GaussianCuspBound 1080 0 a m U)
    {u : Jet} {V : ℕ → ℤ → CuspSeries} (hu : CuspJetApprox m m u.series V)
    {j : ℕ} {g : ℤ → Poly} {G : ℤ → CuspSeries}
    (hG : ∀ p : ℤ, CuspAgree (testJetBudget m-1215*j) (g p).series (G p))
    (hEq : ∀ k p, U k p = if k = j then G p else V k p) :
    CuspJetApprox m m (jetReplace u j g).series U := by
  intro k hk p d hd
  rw [jetReplace_series]
  by_cases hkj : k = j
  · subst k
    rw [ite_eq_left rfl]
    by_cases hp : |p| ≤ 100
    · rw [ite_eq_left hp,hEq,ite_eq_left rfl]
      exact hG p d hd
    · rw [ite_eq_right hp,HahnSeries.coeff_zero]
      exact (hU.testModeZero hm hM ha haM le_rfl hk (lt_of_not_ge hp) d hd).symm
  · rw [ite_eq_right hkj,hEq,ite_eq_right hkj]
    exact hu k hk p d hd

theorem polarPrefix_precision {m a : ℕ} (hm : 2 ≤ m) (hM : m ≤ 5) (ha : 0 < a) (haM : a < m)
    (i : Fin (9*a)) {wQ : ℕ → ℤ → CuspSeries}
    {wallProduct : ℕ → ℕ → Jet → Jet} (hStep : WallProductPrecision m wQ wallProduct)
    (hGauss : ∀ n ≤ a, GaussianCuspBound 1080 0 a m (cuspPolarSeries 1080 wQ a i n) ∧
      GaussianCuspBound 1080 0 a m (cuspPolarDeck 1080 wQ a i n))
    (hDeck : ∀ n ≤ a, cuspDeckSeries 1080 a (cuspPolarSeries 1080 wQ a i n) = cuspPolarDeck 1080 wQ a i n) :
    ∀ n ≤ a, let UV := polarPrefix wallProduct m a i.val n
      CuspJetApprox m m UV.1.series (cuspPolarSeries 1080 wQ a i n) ∧
      CuspJetApprox m m UV.2.series (cuspPolarDeck 1080 wQ a i n) := by
  intro n hn
  induction n with
  | zero =>
    exact ⟨thetaJet_precision hm hM ha haM i,thetaJet_precision hm hM ha haM i⟩
  | succ n ih =>
    have hn' : n ≤ a := by omega
    obtain ⟨hU,hV⟩ := ih hn'
    let u := (polarPrefix wallProduct m a i.val n).1
    let v := (polarPrefix wallProduct m a i.val n).2
    let U := cuspPolarSeries 1080 wQ a i n
    let V := cuspPolarDeck 1080 wQ a i n
    let j := n+1
    let D := wallProduct a j v
    let S := cuspWallProduct 1080 wQ a j V
    let R (p : ℤ) := S j p
    let r (p : ℤ) := D.poly j p
    let b := a-j
    let G (p : ℤ) := cuspCorrectionSeries 1080 b R p
    let g (p : ℤ) := poleCorrection r b p (jetCutoff m j)
    have hjM : j ≤ m := by omega
    have hVL : CuspJetLower j 1215 V := fun k hk p ↦ (hGauss n hn').2.testLower k (hk.trans hjM) p
    obtain ⟨hSL,hSD⟩ := hStep a j hjM hVL
      (fun k hk p ↦ hV k (hk.trans hjM) p : CuspJetApprox m j v.series V)
    have hRL (p : ℤ) : ((-(1215 : ℤ)*j : ℤ) : WithTop ℤ) ≤ (R p).orderTop := hSL j le_rfl p
    have hrR (p : ℤ) : CuspAgree (testJetBudget m-1215*j) (r p).series (R p) := hSD j le_rfl p
    have hrl (p : ℤ) : ((-(1215 : ℤ)*j : ℤ) : WithTop ℤ) ≤ (r p).series.orderTop := by
      apply HahnSeries.le_orderTop_iff_forall.mpr
      intro k hk
      have hk' : (k : ℤ) < -(1215 : ℤ)*j := by exact_mod_cast hk
      have hB := testJetBudget_nonneg hM
      rw [hrR p k (by omega)]
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hk.trans_le (hRL p))
    have hG (p : ℤ) : CuspAgree (testJetBudget m-1215*j) (g p).series (G p) := by
      change CuspAgree _ (poleCorrection r b p (jetCutoff m j)).series (G p)
      rw [← finiteJetCutoff_eq]
      have hP := poleCorrection_precision (b := b)
        (fun hb ↦ testWidth_dvd hb (by have : b ≤ a := Nat.sub_le _ _; omega)) r p (jetCutoff m j)
      exact hP.trans (finiteJetCutoff_eq m j ▸ cuspCorrectionSeries_precision 1080 b (by decide)
        hrR hrl hRL p)
    have hNextU (k : ℕ) (p : ℤ) : cuspPolarSeries 1080 wQ a i (n+1) k p = if k = j then G p else U k p := by
      rw [cuspPolarSeries]
      dsimp only [j,U,V,b,G,R,S,cuspStepSeries]
      rw [hDeck n hn']
      simp only [cuspPolarSeries_eq_zero_of_lt 1080 wQ a i (Nat.lt_succ_self n),sub_zero]
    have hNextV (k : ℕ) (p : ℤ) : cuspPolarDeck 1080 wQ a i (n+1) k p =
        if k = j then G p-R p else V k p := rfl
    rw [polarPrefix]
    have er : D.row j = r := funext (Jet.row_eq_poly D j)
    dsimp only
    rw [show (wallProduct a (n+1) v).row (n+1) = r from er]
    change CuspJetApprox m m (jetReplace u j g).series (cuspPolarSeries 1080 wQ a i (n+1)) ∧
      CuspJetApprox m m (jetReplace v j (fun p ↦ (g p).add ((r p).shift 0 (-1) 1))).series
        (cuspPolarDeck 1080 wQ a i (n+1))
    refine ⟨replacement_precision hm hM ha haM (hGauss (n+1) hn).1 hU hG hNextU,
      replacement_precision hm hM ha haM (hGauss (n+1) hn).2 hV ?_ hNextV⟩
    intro p d hd
    rw [Poly.series_add,Poly.series_shift,HahnSeries.coeff_add,HahnSeries.coeff_sub,HahnSeries.coeff_single_mul,
      sub_zero]
    norm_num
    rw [hG p d hd,hrR p d hd,sub_eq_add_neg]

/-- The finite polar lift agrees with the formal Laurent polar lift through the assigned test
precision. -/
theorem polar_precision {m a : ℕ} (hm : 2 ≤ m) (hM : m ≤ 5) (ha : 0 < a) (haM : a < m)
    (i : Fin (9*a)) {wQ : ℕ → ℤ → CuspSeries}
    {wallProduct : ℕ → ℕ → Jet → Jet} (hStep : WallProductPrecision m wQ wallProduct)
    (hGauss : ∀ n ≤ a, GaussianCuspBound 1080 0 a m (cuspPolarSeries 1080 wQ a i n) ∧
      GaussianCuspBound 1080 0 a m (cuspPolarDeck 1080 wQ a i n))
    (hDeck : ∀ n ≤ a, cuspDeckSeries 1080 a (cuspPolarSeries 1080 wQ a i n) = cuspPolarDeck 1080 wQ a i n) :
    let UV := polar wallProduct m a i.val
    CuspJetApprox m m UV.1.series (cuspPolarSeries 1080 wQ a i a) ∧
      CuspJetApprox m m UV.2.series (cuspPolarDeck 1080 wQ a i a) :=
  polarPrefix_precision hm hM ha haM i hStep hGauss hDeck a le_rfl

end DegreeNine.Finite
