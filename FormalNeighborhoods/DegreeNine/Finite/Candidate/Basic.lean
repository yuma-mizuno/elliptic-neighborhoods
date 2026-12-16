module

public import FormalNeighborhoods.DegreeNine.Finite.Candidate.Data
public import FormalNeighborhoods.DegreeNine.Finite.Polynomial.Series
public import FormalNeighborhoods.DegreeNine.Cusp.ReducedResidual

/-!
# Reduced candidates for the wall rows

A finite row is determined by the entries at the independent indices.
The candidate extends these values by the period and reflection symmetries
and is zero off the indices divisible by three.
-/

@[expose] public section
namespace DegreeNine.Finite

/-- Candidate Laurent wall row, extended from its independent representatives
by the degree-nine symmetries. -/
def candidate (m : ℕ) (p : ℤ) : Poly :=
  if m ≤ 5 ∧ p % 3 = 0 then
    let k := ((p/3) % (m : ℤ)).toNat
    independentCandidate m (min k (m-k))
  else Poly.zero

private theorem candidate_nat (m p : ℕ) :
    candidate m p = if m ≤ 5 ∧ 3 ∣ p then
      independentCandidate m (min ((p/3)%m) (m-((p/3)%m)))
    else Poly.zero := by
  have hD : ((3 : ℤ) ∣ (p : ℤ)) ↔ 3 ∣ p := Int.natCast_dvd_natCast
  have hK : (((p : ℤ)/3) % (m : ℤ)).toNat = p/3%m := by
    change (((p : ℤ)/(↑(3 : ℕ) : ℤ)) % (m : ℤ)).toNat = _
    rw [← Int.natCast_ediv, ← Int.natCast_emod, Int.toNat_natCast]
  simp only [candidate, ← Int.dvd_iff_emod_eq_zero, hD, hK]

theorem candidate_independent {m k : ℕ} (hm : m ≤ 5) (hm₀ : 0 < m) (hk : k ≤ m/2) :
    candidate m (3*(k : ℤ)) = independentCandidate m k := by
  have hk' : k < m := by omega
  rw [show 3*(k : ℤ) = ((3*k : ℕ) : ℤ) by exact_mod_cast rfl, candidate_nat,
    ite_eq_left ⟨hm,dvd_mul_right _ _⟩, Nat.mul_div_cancel_left _ (by decide : 0 < 3),
    Nat.mod_eq_of_lt hk', min_eq_left (by omega)]

theorem candidate_off_support {m : ℕ} {p : ℤ} (hp : ¬ (3 : ℤ) ∣ p) :
    candidate m p = Poly.zero := by simp [candidate, hp]

/-- The table satisfies the support and symmetry conditions of the reduced wall rows. -/
theorem candidate_reduced (m : ℕ) :
    CuspReduced (fun p : Fin (9*m) ↦ (candidate m (p.val : ℤ)).series) := by
  intro p
  rcases canonicalIndex_independent p with ⟨k,hk,hp⟩
  have hm₀ : 0 < m := by have := p.isLt; omega
  change (candidate m (p.val : ℤ)).series =
    if 3 ∣ p.val then (candidate m ((canonicalIndex p).val : ℤ)).series else 0
  by_cases hm : m ≤ 5
  · have hRep : candidate m ((canonicalIndex p).val : ℤ) = independentCandidate m k := by
      rw [hp, Int.natCast_mul]
      exact candidate_independent hm hm₀ hk
    have hIndex : min ((p.val/3)%m) (m-((p.val/3)%m)) = k := by
      change 3 * min ((p.val/3)%m) (m-((p.val/3)%m)) = 3*k at hp
      omega
    rw [candidate_nat, hRep, hIndex]
    by_cases h : 3 ∣ p.val
    · rw [ite_eq_left h, ite_eq_left ⟨hm,h⟩]
    · simp [h,hm]
  · simp [candidate,hm]

private theorem coeff_eval_zero_below (d : ℕ) (xs : Terms) (a : ℤ)
    (hxs : xs.all (fun t ↦ decide (a ≤ t.1)) = true) :
    ∀ e < a, (Poly.eval d xs).coeff e = 0 := by
  intro e he
  induction xs with
  | nil => simp
  | cons t xs ih =>
    obtain ⟨ht,hxs'⟩ := Bool.and_eq_true_iff.mp hxs
    have ht' : a ≤ t.1 := of_decide_eq_true ht
    rcases t with ⟨i,z⟩
    rw [Poly.eval_cons, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne (by omega),
      ih hxs', add_zero]

theorem Poly.series_coeff_zero_below (P : Poly) (a : ℤ)
    (h : P.terms.all (fun t ↦ decide (a ≤ t.1)) = true) (e : ℤ) (he : e < a) :
    P.series.coeff e = 0 := coeff_eval_zero_below P.den P.terms a h e he

private theorem independentCandidate_nonneg {m k : ℕ} (hm : m ≤ 5) (hk : k ≤ 2) :
    (independentCandidate m k).terms.all (fun t ↦ decide (0 ≤ t.1)) = true := by
  interval_cases m <;> interval_cases k <;> decide +kernel

/-- Each component of the proposed table has nonnegative cusp order. -/
theorem candidate_nonneg (m : ℕ) (p : ℤ) : (0 : WithTop ℤ) ≤ (candidate m p).series.orderTop := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro e he
  have he' : e < 0 := by exact_mod_cast he
  unfold candidate
  split
  · rename_i h
    apply Poly.series_coeff_zero_below _ 0 _ e he'
    apply independentCandidate_nonneg h.1
    have h₁ := min_le_left (((p/3) % (m : ℤ)).toNat) (m-((p/3) % (m : ℤ)).toNat)
    have h₂ := min_le_right (((p/3) % (m : ℤ)).toNat) (m-((p/3) % (m : ℤ)).toNat)
    omega
  · simp

namespace Poly

/-- The integer numerator of the coefficient at the specified cusp exponent. -/
def numeratorAt (P : Poly) (e : ℤ) : ℤ :=
  ((P.terms.filter (fun t ↦ t.1 = e)).map Prod.snd).sum

/-- The Laurent coefficient is the numerator at its exponent divided by the common denominator. -/
theorem series_coeff (P : Poly) (e : ℤ) :
    P.series.coeff e = (P.numeratorAt e : ℚ)/P.den := by
  have h (xs : Terms) :
      (eval P.den xs).coeff e =
        ((((xs.filter (fun t ↦ t.1 = e)).map Prod.snd).sum : ℤ) : ℚ)/P.den := by
    induction xs with
    | nil => simp
    | cons t xs ih =>
      obtain ⟨i,z⟩ := t
      rw [eval_cons,HahnSeries.coeff_add,ih]
      by_cases hi : i = e
      · subst i
        simp only [HahnSeries.coeff_single_same, List.filter_cons, decide_true, ite_true,
          List.map_cons,List.sum_cons, Int.cast_add, add_div]
      · rw [HahnSeries.coeff_single_of_ne (Ne.symm hi)]
        simp [hi]
  exact h P.terms

end Poly

/-- A finite candidate has the specified lower bound and seven consecutive
coefficients in the coordinate of width 1080. -/
def CandidateFirstSeven (m k : ℕ) (leading : ℤ) (c : Fin 7 → ℚ) : Prop :=
  (∀ e < leading, (independentCandidate m k).series.coeff e = 0) ∧
  ∀ i : Fin 7, (independentCandidate m k).series.coeff (leading + 1080*i.val) = c i

theorem candidateFirstSeven_of_check (m k : ℕ) (leading : ℤ) (c : Fin 7 → ℚ)
    (h₀ : (independentCandidate m k).terms.all (fun t ↦ decide (leading ≤ t.1)) = true)
    (h₁ : ∀ i : Fin 7, ((independentCandidate m k).numeratorAt (leading + 1080*i.val) : ℚ) /
      (independentCandidate m k).den = c i) : CandidateFirstSeven m k leading c :=
  ⟨Poly.series_coeff_zero_below _ leading h₀, fun i ↦ (Poly.series_coeff _ _).trans (h₁ i)⟩

end DegreeNine.Finite
