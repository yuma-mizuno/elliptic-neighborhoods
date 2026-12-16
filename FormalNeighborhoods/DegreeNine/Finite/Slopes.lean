module

public import FormalNeighborhoods.DegreeNine.Finite.Polynomial.Basic

/-!
# An integer grid for the finite slope window

At heights up to five the relevant rational slopes in the degree-nine
window have denominators dividing 60. An integer grid gives the same slopes
in increasing order.
-/

@[expose] public section
namespace DegreeNine.Finite

/-- The window is open at the left endpoint. 60 clears all denominators up to 5. -/
def grid (N : ℕ) : List ℕ :=
  (List.range 540).filter fun i ↦ (List.range (N+1)).any fun j ↦
    decide (0 < j ∧ (((i : ℤ)-269)*j)%60 = 0)

/-- A candidate slope at an integer point of the common slope grid. -/
def slopeAt (i : ℕ) : ℚ := ((i : ℚ)-269)/60

theorem mem_grid {N i : ℕ} : i ∈ grid N ↔
    i < 540 ∧ ∃ j ≤ N, 0 < j ∧ (((i : ℤ)-269)*j)%60 = 0 := by
  simp only [grid,List.mem_filter,List.mem_range,List.any_eq_true,decide_eq_true_eq,Nat.lt_succ_iff]

/-- Through height five the finite slope grid gives the full increasing list of slopes. -/
theorem slopes_eq_grid {N : ℕ} (hN : N ≤ 5) : DegreeNine.slopes N = (grid N).map slopeAt := by
  have hs : ((grid N).map slopeAt).SortedLT := by
    rw [List.sortedLT_iff_pairwise,List.pairwise_map]
    refine List.Pairwise.imp ?_ (List.pairwise_lt_range.filter _)
    intro i j hij
    unfold slopeAt
    linarith [show (i : ℚ) < j by exact_mod_cast hij]
  unfold DegreeNine.slopes
  refine Eq.trans ?_ hs.sort_toFinset
  apply congrArg (fun t : Finset ℚ ↦ t.sort (· ≤ ·))
  ext s
  simp only [Finset.mem_filter,Finset.mem_biUnion,Finset.mem_Icc,Finset.mem_image,List.mem_toFinset,
    List.mem_map,mem_grid]
  constructor
  · rintro ⟨⟨j,⟨hj,hjN⟩,p,_,rfl⟩,hl,hr⟩
    have hd : (j : ℤ) ∣ 60 := by
      have : j ≤ 5 := by omega
      interval_cases j <;> decide
    obtain ⟨k,hk⟩ := hd
    have hjQ : 0 < (j : ℚ) := by exact_mod_cast hj
    have hkQ : (60 : ℚ) = (j : ℚ)*k := by exact_mod_cast hk
    have he : (p : ℚ) / j * 60 = (p : ℚ)*k := by rw [hkQ]; field_simp
    have hlo : -(269 : ℤ) ≤ p*k := by
      have : (-270 : ℚ) < (p : ℚ)*k := by linarith
      have : (-270 : ℤ) < p*k := by exact_mod_cast this
      omega
    have hhi : p*k ≤ 270 := by
      exact_mod_cast (show (p : ℚ)*k ≤ 270 by linarith)
    refine ⟨(p*k+269).toNat,⟨by omega,j,hjN,hj,?_⟩,?_⟩
    · rw [Int.toNat_of_nonneg (by omega),add_sub_cancel_right,Int.mul_assoc,mul_comm k,← hk]
      simp
    · have hcast : ((p*k+269).toNat : ℚ) = (p : ℚ)*k+269 := by
        exact_mod_cast (show ((p*k+269).toNat : ℤ) = p*k+269 by omega)
      unfold slopeAt
      rw [hcast,add_sub_cancel_right,← he]
      ring
  · rintro ⟨i,⟨hi,j,hjN,hj,h⟩,rfl⟩
    obtain ⟨p,hp⟩ := Int.dvd_iff_emod_eq_zero.mpr h
    have hpQ : ((i : ℚ)-269)*j = 60*p := by exact_mod_cast hp
    have hjQ : 0 < (j : ℚ) := by exact_mod_cast hj
    have hiQ : (i : ℚ) < 540 := by exact_mod_cast hi
    have he : (p : ℚ) / j = slopeAt i := by
      unfold slopeAt
      field_simp
      linarith
    have hb : (-9/2 : ℚ) < slopeAt i ∧ slopeAt i ≤ 9/2 := by
      unfold slopeAt
      constructor <;> linarith [show (0 : ℚ) ≤ i by positivity, show (i : ℚ) ≤ 539 by exact_mod_cast (show i ≤ 539 by omega)]
    refine ⟨⟨j,⟨hj,hjN⟩,p,?_,he⟩,hb⟩
    rw [← he] at hb
    have hlo := (lt_div_iff₀ hjQ).mp hb.1
    have hhi := (div_le_iff₀ hjQ).mp hb.2
    exact_mod_cast (show -(9*(j : ℚ)) ≤ p ∧ (p : ℚ) ≤ 9*j by constructor <;> linarith)

end DegreeNine.Finite
