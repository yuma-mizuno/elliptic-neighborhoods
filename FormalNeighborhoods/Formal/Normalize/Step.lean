module

public import FormalNeighborhoods.Formal.Volume.Basic
public import FormalNeighborhoods.Formal.Flow.Order
public import FormalNeighborhoods.Polar.Flow.Pairing
public import FormalNeighborhoods.Polar.Deck.Flow

/-!
# One transverse order of marked normalization

A change in the top coordinate coefficients changes the deck discrepancy by a difference operator. A wall row and a solution of this equation extend the normalized chart through the next order.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

theorem ChartMap.act_agree (A : ChartMap) {F G : Series} {m : ℕ} (h : AgreeBelow m F G) :
    AgreeBelow m (A.act F) (A.act G) := by
  intro j hj
  funext z
  exact Series.coeff_pull_congr fun i hi ↦ (h i (hi.trans_lt hj)).eventuallyEq

theorem ChartMap.act_deck_leading {d : Data} {A : ChartMap} {F : Series} {m : ℕ}
    (hZ : coeff 0 A.Z = fun z ↦ z + d.τ) (hR : coeff 0 A.R = d.factor (0,1))
    (hF : AgreeBelow m F 0) : AgreeBelow (m+1) (A.act F) (deckNumerator d 0 F) := by
  intro j hj
  funext z
  rw [A.act_at_order (fun i hi ↦ hF i (hi.trans_le (Nat.lt_succ_iff.mp hj))), coeff_mk, hZ, hR]
  simp only [pow_zero, mul_one]
  exact mul_comm _ _

private theorem deckNumerator_agree (d : Data) {F G : Series} {k : ℕ} (h : AgreeBelow k F G) :
    AgreeBelow k (deckNumerator d 0 F) (deckNumerator d 0 G) := by
  intro j hj
  simp only [coeff_mk, h j hj]

private theorem deckNumerator_zero (d : Data) : deckNumerator d 0 0 = 0 := by
  ext j z
  simp

private theorem adPole_sub_left {H K F : Series} (eH : Entire H) (eK : Entire K) :
    ad poleDerivative 0 (H-K) F = ad poleDerivative 0 H F - ad poleDerivative 0 K F := by
  have hl : liftCoeff poleDerivative (H-K) = liftCoeff poleDerivative H - liftCoeff poleDerivative K := by
    ext j z
    simp only [liftCoeff, coeff_mk, map_sub, poleDerivative, Pi.sub_apply]
    rw [deriv_sub (eH j z).differentiableAt (eK j z).differentiableAt, sub_div]
  have he : euler (H-K) = euler H - euler K := by
    ext j
    simp only [coeff_euler, map_sub, mul_sub]
  simp only [ad, hl, he, zero_smul, sub_zero, sub_mul]
  abel

private theorem adPole_add_left {H K F : Series} (eH : Entire H) (eK : Entire K) :
    ad poleDerivative 0 (H+K) F = ad poleDerivative 0 H F + ad poleDerivative 0 K F := by
  rw [← sub_neg_eq_add, adPole_sub_left eH eK.neg, ad_neg_left, sub_neg_eq_add]

/-- In the first degree affected by conjugation, the discrepancy changes by the deck
coboundary of the conjugating Hamiltonian. -/
theorem ChartMap.normalize_step {d : Data} {G : ChartMap} {R K F T : Series} {m k : ℕ}
    (hm : 0 < m) (eZ : Entire G.Z) (eN : Entire G.R)
    (hZ : coeff 0 G.Z = fun z ↦ z + d.τ) (hN : coeff 0 G.R = d.factor (0,1))
    (eR : Entire R) (eK : Entire K) (eF : Entire F)
    (hK : AgreeBelow m K 0) (hF : AgreeBelow k F 0)
    (hG : AgreeBelow (m+k+1) (G.act F) (T + ad poleDerivative 0 R (deckNumerator d 0 F))) :
    AgreeBelow (m+k+1) (poleFlow 0 K (G.act (poleFlow 0 (-K) F)))
      (T + ad poleDerivative 0 (R + K - deckNumerator d 0 K) (deckNumerator d 0 F)) := by
  let E := poleFlow 0 (-K) F
  let B := ad poleDerivative 0 K F
  let D := deckNumerator d 0
  have eE : Entire E := eK.neg.poleFlow eF 0
  have eB : Entire B := eK.adPole eF 0
  have eD : Entire (D F) := eF.deckNumerator 0
  have hB : AgreeBelow (m+k) B 0 := ad_order 0 hK hF
  have hE : AgreeBelow (m+k+1) E (F-B) := by
    simpa only [ad_neg_left, sub_eq_add_neg, E, B] using poleFlow_leading 0 hm hK.neg_zero hF
  have hEF : AgreeBelow (k+1) E F :=
    (poleFlow_identity_below 0 hm hK.neg_zero hF).mono (by omega)
  have hE₀ : AgreeBelow k E 0 := (hEF.mono (by omega)).trans hF
  have hGE : AgreeBelow (k+1) (G.act E) (D F) :=
    (G.act_deck_leading hZ hN hE₀).trans (deckNumerator_agree d hEF)
  have hGE₀ : AgreeBelow k (G.act E) 0 := by
    apply (hGE.mono (by omega)).trans
    simpa only [deckNumerator_zero] using deckNumerator_agree d hF
  have hDelta : AgreeBelow (m+k+1) (G.act E) (T + ad poleDerivative 0 R (D F) - D B) := by
    refine (G.act_agree hE).trans ?_
    rw [G.act_sub eF eB]
    exact hG.sub (G.act_deck_leading hZ hN hB)
  have hAdj : AgreeBelow (m+k+1) (ad poleDerivative 0 K (G.act E)) (ad poleDerivative 0 K (D F)) := by
    simpa only [Nat.add_assoc] using adPole_input_raises 0 hK (G.act_entire eZ eN eE) eD hGE
  have hc := (poleFlow_leading 0 hm hK hGE₀).trans (hDelta.add hAdj)
  change AgreeBelow (m+k+1) (poleFlow 0 K (G.act E)) (T + ad poleDerivative 0 (R + K - D K) (D F))
  have eSum : Entire (R + K) := fun j z ↦ by rw [map_add]; exact (eR j z).add (eK j z)
  rw [adPole_sub_left eSum (eK.deckNumerator 0), adPole_add_left eR eK]
  have he : D B = ad poleDerivative 0 (D K) (D F) := deckNumerator_ad 0 eK eF
  rw [he] at hc
  convert hc using 1
  abel

end FormalNeighborhoods
