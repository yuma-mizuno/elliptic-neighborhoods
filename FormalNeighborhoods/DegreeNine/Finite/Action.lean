module

public import FormalNeighborhoods.DegreeNine.Finite.Jet

/-!
# Finite Hamiltonian action on Laurent jets

Each ray term shifts the transverse height and elliptic mode and multiplies
by the corresponding coefficient of the pole Hamiltonian derivative. The
indexed formula describes its action on the underlying Laurent series.
-/

@[expose] public section
namespace DegreeNine.Finite

open FormalNeighborhoods.LaurentDifference

/-- A finite list of radial orders, Fourier shifts and cusp Laurent polynomials belonging to one
slope. -/
abbrev Ray := List (ℕ × ℤ × Poly)

/-- Add the contribution of one Hamiltonian term on one jet entry, shifting height and mode and
truncating at the cusp cutoff. -/
def adTerm (h : ℕ) (l : ℤ) (Q : Poly) (a height top i : ℕ) (t : (ℕ × ℤ) × Poly)
    (out : Jet) : Jet :=
  let (j,p) := t.1
  let z := (h : ℤ)*p+l*((j : ℤ)-a)
  if j+h ≤ height ∧ z ≠ 0 then
    Jet.put (j+h,p-l) ((t.2.mul Q (jetCutoff top (j+h))).shift 0 z i) out
  else out

/-- Apply the pole bracket of one Hamiltonian mode to a finite jet, with the specified divisor and
cutoffs. -/
def adOne (h : ℕ) (l : ℤ) (Q : Poly) (a height top i : ℕ) (U : Jet) : Jet :=
  if Q.terms.isEmpty then [] else U.foldr (adTerm h l Q a height top i) []

/-- Sum the contributions of a finite ray to the pole bracket of a finite jet. -/
def ad (U : Jet) (H : Ray) (a height top i : ℕ) : Jet :=
  H.foldr (fun t out ↦ (adOne t.1 t.2.1 t.2.2 a height top i U).add out) []

/-- The Laurent action of a finite ray on the coefficient of a specified radial order and
Fourier mode. -/
noncomputable def rayIndexedAction (H : Ray) (a i : ℕ) (U : ℕ → ℤ → CuspSeries) (j : ℕ) (p : ℤ) : CuspSeries :=
  (H.map fun (h,l,Q) ↦ if h ≤ j then
    cuspConstant (((h : ℚ)*((p+l : ℤ) : ℚ)+(l : ℚ)*(((j-h : ℕ) : ℚ)-a))/i) *
      (U (j-h) (p+l)*Q.series) else 0).sum


theorem adOne_agrees (U : Jet) (h : ℕ) (l : ℤ) (Q : Poly) (a height top i : ℕ)
    {j : ℕ} (hj : j ≤ height) (p : ℤ) :
    CuspAgree (jetCutoff top j) ((adOne h l Q a height top i U).series j p)
      (if h ≤ j then cuspConstant (((h : ℚ)*((p+l : ℤ) : ℚ)+(l : ℚ)*(((j-h : ℕ) : ℚ)-a))/i) *
        (U.series (j-h) (p+l)*Q.series) else 0) := by
  unfold adOne
  split
  · rename_i hq
    simp [Poly.series_of_empty hq, CuspAgree.refl]
  induction U with
  | nil => simp [CuspAgree.refl]
  | cons t U ih =>
    obtain ⟨⟨k,q⟩,P⟩ := t
    rw [List.foldr_cons,Jet.series_cons]
    dsimp only [adTerm]
    by_cases he : k+h = j ∧ q-l = p
    · obtain ⟨rfl,rfl⟩ := he
      simp only [Nat.le_add_left,↓reduceIte,Nat.add_sub_cancel,sub_add_cancel,add_mul,mul_add]
      let z := (h : ℤ)*q+l*((k : ℤ)-a)
      have hz : (h : ℚ)*q+l*((k : ℚ)-a) = (z : ℚ) := by simp [z]
      simp only [Nat.le_add_left,↓reduceIte,Nat.add_sub_cancel,sub_add_cancel] at ih
      rw [hz] at ih ⊢
      by_cases h0 : z = 0
      · rw [ite_eq_right (show ¬(k+h ≤ height ∧ z ≠ 0) by tauto)]
        simp only [h0,Int.cast_zero,
          zero_div,cuspConstant,map_zero,zero_mul,zero_add] at ih ⊢
        exact ih
      rw [ite_eq_left ⟨hj,h0⟩,Jet.series_put,ite_eq_left rfl,Poly.series_shift]
      refine CuspAgree.add ?_ ih
      intro n hn
      change _ = (HahnSeries.single 0 ((z : ℚ)/i) * (P.series * Q.series)).coeff n
      rw [HahnSeries.coeff_single_mul,HahnSeries.coeff_single_mul,sub_zero,P.series_mul Q _ n hn]
    · have hne : (k+h,q-l) ≠ (j,p) := by simp only [ne_eq,Prod.mk.injEq]; exact he
      have hR : (if h ≤ j then cuspConstant (((h : ℚ)*((p+l : ℤ) : ℚ)+(l : ℚ)*(((j-h : ℕ) : ℚ)-a))/i) *
            (((if (k,q) = (j-h,p+l) then P.series else 0) + Jet.series U (j-h) (p+l))*Q.series)
            else 0) = (if h ≤ j then cuspConstant (((h : ℚ)*((p+l : ℤ) : ℚ)+(l : ℚ)*(((j-h : ℕ) : ℚ)-a))/i) *
            (Jet.series U (j-h) (p+l)*Q.series) else 0) := by
        split
        · rw [ite_eq_right (by simp only [Prod.mk.injEq]; omega),zero_add]
        · rfl
      rw [hR]
      split
      · rw [Jet.series_put,ite_eq_right hne,zero_add]; exact ih
      · exact ih

theorem ad_agrees (U : Jet) (H : Ray) (a height top i : ℕ) {j : ℕ} (hj : j ≤ height) (p : ℤ) :
    CuspAgree (jetCutoff top j) ((ad U H a height top i).series j p)
      (rayIndexedAction H a i U.series j p) := by
  induction H with
  | nil => simp [ad,rayIndexedAction,CuspAgree.refl]
  | cons t H ih =>
    obtain ⟨h,l,Q⟩ := t
    simp only [ad,List.foldr_cons,Jet.series_add,rayIndexedAction,List.map_cons,List.sum_cons]
    exact (adOne_agrees U h l Q a height top i hj p).add ih

end DegreeNine.Finite
