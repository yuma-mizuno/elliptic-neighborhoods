module

public import FormalNeighborhoods.DegreeNine.Finite.Polynomial.Series
public import FormalNeighborhoods.DegreeNine.Finite.Matrix.Laurent

/-!
# Finite normalized cusp matrix rows

A matrix row acts on the candidate by finitely many quadratic Laurent
shifts with rational weights. At width 1080 the result agrees with the
formal matrix product through the row cutoff.
-/

@[expose] public section
namespace DegreeNine.Finite
open scoped Matrix

/-- The ratio of the common test width 1080 to the natural width of the height-`m` obstruction
matrix. -/
def matrixRamification (m : ℕ) : ℕ := 1080/(18*m*(m-1))

/-- The obstruction matrix column for row `p` and integer lift `h`. -/
def matrixCol (m p : ℕ) (h : ℤ) : ℕ := ((p+9*h) % (9*(m : ℤ))).toNat

/-- The signed Fourier index in the numerator of the matrix entry associated with the integer lift
`h`. -/
def matrixNum (m p : ℕ) (h : ℤ) : ℤ := (m-p%m : ℕ) + 9*((m : ℤ)-1)*h

/-- The cusp exponent of the contribution of an integer lift to a matrix row. -/
def matrixExponent (m p : ℕ) (h : ℤ) : ℤ :=
  (matrixRamification m * ((matrixNum m p h)^2 - ((m-p%m : ℕ) : ℤ)^2).toNat : ℕ)

/-- The contribution of a single integer lift to a normalized matrix row, including its cusp
exponent and rational factor. -/
def matrixTerm (Y : ℕ → Poly) (m p : ℕ) (h : ℤ) : Poly :=
  (Y (matrixCol m p h)).shift (matrixExponent m p h) (matrixNum m p h) (m-p%m)

private def matrixRowRaw (Y : ℕ → Poly) (m p : ℕ) : Poly :=
  (List.range 201).foldr (fun (i : ℕ) P ↦ (matrixTerm Y m p ((i : ℤ)-100)).add P) Poly.zero

/-- The contribution of one integer lift to a normalized matrix row, restricted to the cusp cutoff.
-/
def matrixCutTerm (Y : ℕ → Poly) (m p : ℕ) (h : ℤ) : Poly :=
  if matrixExponent m p h ≤ cutoff m then (matrixTerm Y m p h).cut (cutoff m)
  else Poly.zero

/-- Multiply by a normalized cusp matrix row through the required cutoff. -/
def matrixRow (Y : ℕ → Poly) (m p : ℕ) : Poly :=
  (List.range 201).foldr (fun (i : ℕ) P ↦ (matrixCutTerm Y m p ((i : ℤ)-100)).add P) Poly.zero

theorem matrixRamification_width {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5) :
    1080 = 18*m*(m-1)*matrixRamification m := by
  interval_cases m <;> decide

theorem matrixRamification_pos {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 5) :
    0 < matrixRamification m := by
  interval_cases m <;> decide

private theorem matrixCol_eq {m : ℕ} [NeZero (9*m)] (p : Fin (9*m)) (h : ℤ) :
    matrixCol m p.val h = (cuspRowColumn p h).val := by
  rw [matrixCol, cuspRowColumn, finEquiv_symm_val]
  have he : (((p.val : ℤ)+9*h : ℤ) : ZMod (9*m)) =
      (p.val : ZMod (9*m)) + 9*(h : ZMod (9*m)) := by push_cast; rfl
  rw [← he, ← Int.toNat_natCast ((↑((p.val : ℤ)+9*h) : ZMod (9*m)).val), ZMod.val_intCast]
  push_cast
  rfl

private theorem matrixTerm_series {m : ℕ} [NeZero (9*m)] (Y : ℕ → Poly)
    (p : Fin (9*m)) (h : ℤ) :
    (matrixTerm Y m p.val h).series = HahnSeries.single
      (cuspRowExponent m p.val (matrixRamification m) h : ℤ)
      (((cuspRowDifference m p.val : ℚ) + 9*((m : ℚ)-1)*(h : ℚ)) / cuspRowDifference m p.val) *
        (Y (cuspRowColumn p h).val).series := by
  rw [matrixTerm, Poly.series_shift, matrixCol_eq]
  unfold matrixExponent cuspRowExponent matrixNum cuspRowDifference
  push_cast
  rfl

private theorem translate_range_eq :
    let e : ℕ ↪ ℤ := ⟨fun i ↦ (i : ℤ)-100, by
      intro x y he
      change (x : ℤ)-100 = (y : ℤ)-100 at he
      omega⟩
    (Finset.range 201).map e = Finset.Icc (-100 : ℤ) 100 := by
  intro e
  ext h
  simp only [Finset.mem_map, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨i,hi,rfl⟩
    change -100 ≤ (i : ℤ)-100 ∧ (i : ℤ)-100 ≤ 100
    omega
  · intro hh
    refine ⟨(h+100).toNat, by omega, ?_⟩
    change (((h+100).toNat : ℕ) : ℤ)-100 = h
    omega

private theorem series_fold_matrixTerm (Y : ℕ → Poly) (m p : ℕ) (l : List ℕ) :
    (l.foldr (fun (i : ℕ) P ↦ (matrixTerm Y m p ((i : ℤ)-100)).add P) Poly.zero).series =
      (l.map fun (i : ℕ) ↦ (matrixTerm Y m p ((i : ℤ)-100)).series).sum := by
  induction l with
  | nil => exact Poly.series_zero
  | cons i l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Poly.series_add, ih]

private theorem sum_translate_range {A : Type*} [AddCommMonoid A] (f : ℤ → A) :
    (∑ i ∈ Finset.range 201, f ((i : ℤ)-100)) = ∑ h ∈ Finset.Icc (-100 : ℤ) 100, f h := by
  let e : ℕ ↪ ℤ := ⟨fun i ↦ (i : ℤ)-100, by
    intro x y he
    change (x : ℤ)-100 = (y : ℤ)-100 at he
    omega⟩
  calc
    (∑ i ∈ Finset.range 201, f ((i : ℤ)-100)) = ∑ h ∈ (Finset.range 201).map e, f h :=
      (Finset.sum_map (Finset.range 201) e f).symm
    _ = _ := congrArg (fun s : Finset ℤ ↦ ∑ i ∈ s, f i) translate_range_eq

private theorem matrixRowRaw_series (Y : ℕ → Poly) (m p : ℕ) :
    (matrixRowRaw Y m p).series = ∑ h ∈ Finset.Icc (-100 : ℤ) 100, (matrixTerm Y m p h).series := by
  calc
    (matrixRowRaw Y m p).series = ((List.range 201).map
        (fun i : ℕ ↦ (matrixTerm Y m p ((i : ℤ)-100)).series)).sum :=
      series_fold_matrixTerm Y m p (List.range 201)
    _ = ∑ i ∈ Finset.range 201, (matrixTerm Y m p ((i : ℤ)-100)).series :=
      by rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    _ = _ := sum_translate_range (fun h ↦ (matrixTerm Y m p h).series)

private theorem matrixCutTerm_agrees {m : ℕ} [NeZero (9*m)] (Y : ℕ → Poly)
    (hY : ∀ j : Fin (9*m), (0 : WithTop ℤ) ≤ (Y j.val).series.orderTop) (p : Fin (9*m)) (h : ℤ) :
    CuspAgree (cutoff m) (matrixCutTerm Y m p.val h).series (matrixTerm Y m p.val h).series := by
  unfold matrixCutTerm
  split
  · exact Poly.series_cut _ _
  · rename_i hCut
    intro e he
    rw [Poly.series_zero, HahnSeries.coeff_zero, matrixTerm_series Y p, HahnSeries.coeff_single_mul]
    have hShift : (cuspRowExponent m p.val (matrixRamification m) h : ℤ) = matrixExponent m p.val h :=
      rfl
    rw [hShift, HahnSeries.le_orderTop_iff_forall.mp (hY _) _ (by exact_mod_cast (by omega :
      e - matrixExponent m p.val h < 0)), mul_zero]

private theorem matrixRow_cut_agrees {m : ℕ} [NeZero (9*m)] (Y : ℕ → Poly)
    (hY : ∀ j : Fin (9*m), (0 : WithTop ℤ) ≤ (Y j.val).series.orderTop) (p : Fin (9*m)) :
    CuspAgree (cutoff m) (matrixRow Y m p.val).series (matrixRowRaw Y m p.val).series := by
  have hl (l : List ℕ) :
      CuspAgree (cutoff m)
        (l.foldr (fun (i : ℕ) P ↦ (matrixCutTerm Y m p.val ((i : ℤ)-100)).add P) Poly.zero).series
        (l.foldr (fun (i : ℕ) P ↦ (matrixTerm Y m p.val ((i : ℤ)-100)).add P) Poly.zero).series := by
    induction l with
    | nil => exact CuspAgree.refl _ _
    | cons i l ih =>
      intro e he
      simp only [List.foldr_cons, Poly.series_add, HahnSeries.coeff_add,
        matrixCutTerm_agrees Y hY p _ e he, ih e he]
  exact hl (List.range 201)

/-- Through the test cutoff the finite matrix row matches the Laurent matrix action on inputs of
nonnegative cusp order. -/
theorem matrixRow_agrees {m : ℕ} [NeZero (9*m)] (hm : 2 ≤ m) (hm' : m ≤ 5) (Y : ℕ → Poly)
    (hY : ∀ j : Fin (9*m), (0 : WithTop ℤ) ≤ (Y j.val).series.orderTop) (p : Fin (9*m)) :
    CuspAgree (cutoff m) (matrixRow Y m p.val).series
      ((cuspMatrixLaurent (matrixRamification m) *ᵥ fun j ↦ (Y j.val).series) p) := by
  have hva := matrixRamification_pos hm hm'
  have h := cuspMatrixLaurent_mulVec_finite hm hva (Finset.Icc (-100 : ℤ) 100) (cutoff m) p hY
    (fun h hh ↦ cuspRowExponent_mem_cutoff hm hm' hva p.val le_rfl h hh)
  have hEq : CuspAgree (cutoff m) (matrixRowRaw Y m p.val).series
      ((cuspMatrixLaurent (matrixRamification m) *ᵥ fun j ↦ (Y j.val).series) p) := by
    rw [matrixRowRaw_series]
    exact (show (∑ h ∈ Finset.Icc (-100 : ℤ) 100, (matrixTerm Y m p.val h).series) = _ from
      Finset.sum_congr rfl fun h _ ↦ matrixTerm_series Y p h) ▸ h
  exact (matrixRow_cut_agrees Y hY p).trans hEq

end DegreeNine.Finite
