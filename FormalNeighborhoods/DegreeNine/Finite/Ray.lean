module

public import FormalNeighborhoods.DegreeNine.Finite.Flow

/-!
# Finite Laurent amplitudes of a wall ray

Each transverse height contributes the mode on the chosen rational slope,
with the inverse Gaussian attached to the wall coefficient. The Laurent
row bounds control the accuracy of this amplitude.
-/

@[expose] public section
namespace DegreeNine.Finite

/-- The finite cusp polynomial of the ray at height `j`, shifted by the Gaussian exponent at width
1080 when the mode is integral. -/
def rayEntry (w : ℕ → ℤ → Poly) (_ : ℕ) (s : ℚ) (j : ℕ) : Poly :=
  let p : ℤ := ⌊s*j⌋
  if 0 < j ∧ (p : ℚ) = s*j then (w j p).shift (-(1080*p*p/(18*(j : ℤ)))) 1 1
  else Poly.zero

/-- The finite ray at slope `s` specified by the wall rows below height `m`. -/
def rayAt (w : ℕ → ℤ → Poly) (m : ℕ) (s : ℚ) : Ray :=
  (List.range m).map fun j ↦ (j,⌊s*j⌋,rayEntry w m s j)


/-- Agreement of the input wall rows below height `m` with their formal Laurent coefficients
through the test cutoffs. -/
def LowerRowsAgree (m : ℕ) (w : ℕ → ℤ → Poly) (wQ : ℕ → ℤ → CuspSeries) : Prop :=
  (∀ j ≥ m, ∀ p : ℤ, wQ j p = 0) ∧
  ∀ j < m, 0 < j → ∀ p : ℤ,
    0 ≤ (wQ j p).orderTop ∧ CuspAgree (cutoff j) ((w j p).series) (wQ j p)

theorem rayAt_mem (w : ℕ → ℤ → Poly) (m : ℕ) (s : ℚ) {x : ℕ × ℤ × Poly}
    (hx : x ∈ (rayAt w m s)) :
    ∃ j < m, x = (j,⌊s*j⌋,rayEntry w m s j) := by
  simp only [rayAt] at hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact ⟨j,List.mem_range.mp hj,rfl⟩

theorem rayAmplitude_rayAt (w : ℕ → ℤ → Poly) (m : ℕ) (s : ℚ) (j : ℕ) :
    rayAmplitude (rayAt w m s) j = if j < m then (rayEntry w m s j).series else 0 := by
  simp only [rayAmplitude, rayAt, List.map_map]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  by_cases hj : j < m
  · rw [ite_eq_left hj,Finset.sum_eq_single j]
    · simp
    · intro k _ hne
      simp [hne]
    · exact fun hn ↦ (hn (Finset.mem_range.mpr hj)).elim
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have h := Finset.mem_range.mp hk
      simp [show k ≠ j by omega]

private theorem gaussianShift_le (j : ℕ) (hj : 0 < j) (s : ℚ) (hs : -(9/2 : ℚ) ≤ s ∧ s ≤ 9/2)
    (h : ((⌊s*j⌋ : ℤ) : ℚ) = s*j) (L : ℕ) (hL : (1080 : ℕ) = 18*j*L) :
    (L : ℤ)*⌊s*j⌋^2 ≤ 1215*j := by
  have hjQ : 0 < (j : ℚ) := by exact_mod_cast hj
  have hLQ : (1080 : ℚ) = 18*(j : ℚ)*L := by exact_mod_cast hL
  have hsAbs : |s| ≤ 9/2 := abs_le.mpr hs
  have hl : |((⌊s*j⌋ : ℤ) : ℚ)| ≤ 9*j/2 := by
    rw [h,abs_mul,abs_of_pos hjQ]
    linarith [mul_le_mul_of_nonneg_right hsAbs hjQ.le]
  have hl2 := (sq_le_sq₀ (abs_nonneg ((⌊s*j⌋ : ℤ) : ℚ)) (by positivity : 0 ≤ 9*(j : ℚ)/2)).mpr hl
  rw [sq_abs] at hl2
  have h := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ (L : ℚ) by positivity)
  have he : (L : ℚ)*(9*j/2)^2 = 1215*j := by
    calc
      _ = (18*(j : ℚ)*L)*(9*j/8) := by ring
      _ = _ := by rw [← hLQ]; ring
  rw [he] at h
  exact_mod_cast h

/-- The finite ray has the required cusp-order bounds and agrees with the formal wall amplitude
to the prescribed precision. -/
theorem rayAt_precision {m : ℕ} (hm : 2 ≤ m) (hM : m ≤ 5) {w : ℕ → ℤ → Poly} {wQ : ℕ → ℤ → CuspSeries}
    (hW : LowerRowsAgree m w wQ) {s : ℚ} (hs : -(9/2 : ℚ) ≤ s ∧ s ≤ 9/2) :
    RayLower (rayAt w m s) ∧
    (∀ j : ℕ, ((-(1215 : ℤ)*j : ℤ) : WithTop ℤ) ≤ (wallCuspAmplitude 1080 wQ s j).orderTop) ∧
      ∀ j : ℕ, CuspAgree (jetCutoff m j) (rayAmplitude (rayAt w m s) j) (wallCuspAmplitude 1080 wQ s j) := by
  have hZero := Poly.series_zero
  have hAmp (j : ℕ) :
      ((-(1215 : ℤ)*j : ℤ) : WithTop ℤ) ≤ (wallCuspAmplitude 1080 wQ s j).orderTop ∧
      CuspAgree (jetCutoff m j) (if j < m then (rayEntry w m s j).series else 0) (wallCuspAmplitude 1080 wQ s j) := by
    let p : ℤ := ⌊s*j⌋
    by_cases hj : j < m
    · by_cases h : 0 < j ∧ (p : ℚ) = s*j
      · obtain ⟨L,hL⟩ := testWidth_dvd h.1 (hj.le.trans hM)
        have hLz : (1080 : ℤ) = 18*(j : ℤ)*L := by exact_mod_cast hL
        have hQL : (1080 : ℕ)/(18*j) = L := by
          rw [hL,Nat.mul_div_cancel_left _ (by omega : 0 < 18*j)]
        have hγ := gaussianShift_le j h.1 s hs h.2 L hL
        let e := -(L : ℤ)*p^2
        have he : - ((1080 : ℤ)*p*p/(18*(j : ℤ))) = e := by
          rw [hLz,show (18*(j : ℤ)*L)*p*p = ((L : ℤ)*p^2)*(18*j) by ring,
            Int.mul_ediv_cancel _ (by omega : (18 : ℤ)*j ≠ 0)]
          dsimp [e]
          ring
        have hAe : wallCuspAmplitude 1080 wQ s j = HahnSeries.single e 1*wQ j p := by
          unfold wallCuspAmplitude
          rw [ite_eq_left h,hQL,mul_comm]
        obtain ⟨hLo,hA⟩ := hW.2 j hj h.1 p
        rw [ite_eq_left hj,hAe]
        have hLw : (e : WithTop ℤ) ≤ (HahnSeries.single e (1 : ℚ)).orderTop := by
          rw [HahnSeries.orderTop_single one_ne_zero]
        have hBound := (add_le_add hLw hLo).trans HahnSeries.orderTop_add_le_mul
        rw [add_zero] at hBound
        have heL : (-(1215 : ℤ)*j : WithTop ℤ) ≤ e := by
          exact_mod_cast (show -(1215 : ℤ)*j ≤ e by dsimp [e,p]; linarith)
        refine ⟨heL.trans hBound,?_⟩
        have hEntry : rayEntry w m s j = (w j p).shift e 1 1 := by
          unfold rayEntry
          rw [ite_eq_left h,he]
        rw [hEntry,Poly.series_shift,Int.cast_one,Nat.cast_one,div_one]
        refine CuspAgree.shift (hA.mono ?_) 1
        have hL' := lower_wall_test_cutoff hM hj
        have hC : (cutoff m+120+1215*m : ℚ) < cutoff j := by
          unfold cutoff testCutoff at *
          push_cast
          linarith
        have hC' : cutoff m+120+1215*m < cutoff j := by exact_mod_cast hC
        rw [jetCutoff_eq]
        dsimp [e,p]
        linarith
      · rw [ite_eq_left hj,rayEntry,wallCuspAmplitude,ite_eq_right h,ite_eq_right h,hZero]
        exact ⟨by simp,CuspAgree.refl _ _⟩
    · simp only [wallCuspAmplitude,hW.1 j (by omega) _,zero_mul,ite_self,ite_eq_right hj]
      simp [CuspAgree.refl]
  refine ⟨?_,fun j ↦ (hAmp j).1,fun j ↦ ?_⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := rayAt_mem w m s hx
    apply HahnSeries.le_orderTop_iff_forall.mpr
    intro n hn
    have hN : n < -(1215 : ℤ)*j := by exact_mod_cast hn
    have hB : n ≤ jetCutoff m j := by rw [jetCutoff_eq]; unfold cutoff; omega
    have h := (hAmp j).2 n hB
    rw [ite_eq_left hj] at h
    exact h.trans (HahnSeries.coeff_eq_zero_of_lt_orderTop (hn.trans_le (hAmp j).1))
  · rw [rayAmplitude_rayAt]
    exact (hAmp j).2


end DegreeNine.Finite
