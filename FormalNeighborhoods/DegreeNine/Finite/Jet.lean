module

public import FormalNeighborhoods.DegreeNine.Finite.Polynomial.Series

/-!
# Sparse jets in height and elliptic mode

A finite jet stores Laurent polynomials indexed by height and elliptic mode.
Missing keys represent zero. Reading the Laurent series at a key sums all
entries at that key.
-/

@[expose] public section
namespace DegreeNine.Finite

theorem _root_.DegreeNine.CuspAgree.add {B : ℤ} {P P' Q Q' : CuspSeries}
    (hP : CuspAgree B P P') (hQ : CuspAgree B Q Q') : CuspAgree B (P+Q) (P'+Q') :=
  fun n hn ↦ by rw [HahnSeries.coeff_add,HahnSeries.coeff_add,hP n hn,hQ n hn]

theorem Poly.series_of_empty {P : Poly} (h : P.terms.isEmpty) : P.series = 0 := by
  rw [Poly.series,List.isEmpty_iff.mp h,Poly.eval_nil]

namespace Jet

@[simp] theorem series_nil (j : ℕ) (p : ℤ) : Jet.series [] j p = 0 := Poly.series_zero

theorem series_cons (k : ℕ × ℤ) (P : Poly) (U : Jet) (j : ℕ) (p : ℤ) :
    Jet.series ((k,P)::U) j p = (if k = (j,p) then P.series else 0) + U.series j p := by
  simp only [series,poly,List.foldr_cons]
  split <;> simp

@[simp] theorem series_append (U V : Jet) (j : ℕ) (p : ℤ) :
    Jet.series (U ++ V) j p = U.series j p + V.series j p := by
  induction U with
  | nil => simp
  | cons t U ih =>
    obtain ⟨k,P⟩ := t
    rw [List.cons_append,series_cons,ih,series_cons,add_assoc]

/-- Prepend a contribution at the given height and mode, omitting polynomials with empty support. -/
def put (k : ℕ × ℤ) (P : Poly) (U : Jet) : Jet := if P.terms.isEmpty then U else (k,P)::U

theorem series_put (k : ℕ × ℤ) (P : Poly) (U : Jet) (j : ℕ) (p : ℤ) :
    (put k P U).series j p = (if k = (j,p) then P.series else 0) + U.series j p := by
  rw [put]
  split
  · rename_i h
    simp [Poly.series_of_empty h]
  · rw [series_cons]

/-- Merge a jet entry with the right-hand jet, adding the polynomials when the keys coincide. -/
def addRight (k : ℕ × ℤ) (P : Poly) (U : Jet) (cont : Jet → Jet) : Jet → Jet
  | [] => (k,P)::U
  | (l,Q)::V =>
    if k = l then put k (P.add Q) (cont V)
    else if k.1 < l.1 ∨ (k.1 = l.1 ∧ k.2 < l.2) then (k,P)::cont ((l,Q)::V)
    else (l,Q)::addRight k P U cont V

/-- Add jets by merging their height and mode entries. -/
def add : Jet → Jet → Jet
  | [] => id
  | (k,P)::U => addRight k P U (add U)

private theorem series_addRight (j : ℕ) (p : ℤ) (k : ℕ × ℤ) (P : Poly) (U : Jet) (cont : Jet → Jet)
    (ih : ∀ V, (cont V).series j p = U.series j p + V.series j p) (V : Jet) :
    (addRight k P U cont V).series j p = Jet.series ((k,P)::U) j p + V.series j p := by
  induction V with
  | nil => simp [addRight]
  | cons t V h =>
    obtain ⟨l,Q⟩ := t
    rw [addRight]
    split_ifs with he
    · subst l
      rw [series_put,Poly.series_add,ih,series_cons,series_cons]
      split <;> abel
    · rw [series_cons,ih,series_cons k,add_assoc]
    · rw [series_cons,h,series_cons l]; abel

@[simp] theorem series_add (U V : Jet) (j : ℕ) (p : ℤ) :
    (U.add V).series j p = U.series j p + V.series j p := by
  induction U generalizing V with
  | nil => simp [add]
  | cons t U ih => obtain ⟨k,P⟩ := t; exact series_addRight j p k P U _ ih V

end Jet
end DegreeNine.Finite
