module

public import FormalNeighborhoods.DegreeNine.Finite.Ray
public import FormalNeighborhoods.DegreeNine.Finite.Slopes

/-!
# Finite ordered wall product

Slope-ordered finite ray flows act on a truncated polar jet.
Their Laurent interpretation agrees with the formal ordered wall product
through the coefficient cutoffs.
-/

@[expose] public section
namespace DegreeNine.Finite

/-- The precomputed lists of slope-grid indices for cutoffs through height five, with an empty list
above height five. -/
def gridFast : ℕ → List ℕ
  | 0 => []
  | 1 => [29,89,149,209,269,329,389,449,509]
  | 2 => [29,59,89,119,149,179,209,239,269,299,329,359,389,419,449,479,509,539]
  | 3 => [9,29,49,59,69,89,109,119,129,149,169,179,189,209,229,239,249,269,289,299,309,329,349,359,369,389,409,419,429,449,469,479,489,509,529,539]
  | 4 => [9,14,29,44,49,59,69,74,89,104,109,119,129,134,149,164,169,179,189,194,209,224,229,239,249,254,269,284,289,299,309,314,329,344,349,359,369,374,389,404,409,419,429,434,449,464,469,479,489,494,509,524,529,539]
  | 5 => [5,9,14,17,29,41,44,49,53,59,65,69,74,77,89,101,104,109,113,119,125,129,134,137,149,161,164,169,173,179,185,189,194,197,209,221,224,229,233,239,245,249,254,257,269,281,284,289,293,299,305,309,314,317,329,341,344,349,353,359,365,369,374,377,389,401,404,409,413,419,425,429,434,437,449,461,464,469,473,479,485,489,494,497,509,521,524,529,533,539]
  | _ => []

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem gridFast_eq {N : ℕ} (h : N ≤ 5) : gridFast N = grid N := by
  interval_cases N <;> decide +kernel

/-- The ordered product of finite wall flows on a polar jet. -/
def step (W : ℕ → ℤ → Poly) (a N m : ℕ) (U : Jet) : Jet :=
  ((gridFast N).map slopeAt).foldr (fun s V ↦ flow V (rayAt W m s) a N m) U

/-- The finite and formal ordered wall products agree through the assigned cusp precision. -/
theorem step_precision {top : ℕ} (hm : 2 ≤ top) (hM : top ≤ 5)
    {w : ℕ → ℤ → Poly} {wQ : ℕ → ℤ → CuspSeries} (hW : LowerRowsAgree top w wQ)
    (a N : ℕ) (hN : N ≤ top) {U : Jet} {V : ℕ → ℤ → CuspSeries} (hV : CuspJetLower N 1215 V)
    (hUV : JetCutAgree N top U.series V) :
    let S := (DegreeNine.slopes N).foldr (fun s ↦ wallCuspFlow (wallCuspAmplitude 1080 wQ s) s a) V
    CuspJetLower N 1215 S ∧ JetCutAgree N top (step w a N top U).series S := by
  unfold step
  rw [gridFast_eq (hN.trans hM),← slopes_eq_grid (hN.trans hM)]
  have hFold (ss : List ℚ) (hs : ∀ s ∈ ss, -(9/2 : ℚ) ≤ s ∧ s ≤ 9/2) :
      let S := ss.foldr (fun s ↦ wallCuspFlow (wallCuspAmplitude 1080 wQ s) s a) V
      let T := ss.foldr (fun s O ↦ flow O (rayAt w top s) a N top) U
      CuspJetLower N 1215 S ∧ JetCutAgree N top T.series S := by
    induction ss with
    | nil => exact ⟨hV,hUV⟩
    | cons s ss ih =>
      let S := ss.foldr (fun s ↦ wallCuspFlow (wallCuspAmplitude 1080 wQ s) s a) V
      let T := ss.foldr (fun s O ↦ flow O (rayAt w top s) a N top) U
      obtain ⟨hS,hST⟩ := ih (fun s' hs' ↦ hs s' (List.mem_cons_of_mem _ hs'))
      obtain ⟨hRay,hOrder,hAmp⟩ := rayAt_precision hm hM hW (hs s (List.mem_cons_self ..))
      have hA (j : ℕ) (hj : j ≤ N) : ((-(1215 : ℤ)*j : ℤ) : WithTop ℤ) ≤ (rayAmplitude (rayAt w top s) j).orderTop := by
        apply HahnSeries.le_orderTop_iff_forall.mpr
        intro n hn
        have hN' : n < -(1215 : ℤ)*j := by exact_mod_cast hn
        have hnB : n ≤ jetCutoff top j := by rw [jetCutoff_eq]; unfold cutoff; omega
        rw [hAmp j n hnB]
        exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hn.trans_le (hOrder j))
      have hRayOrder (x : ℕ × ℤ × Poly) (hx : x ∈ (rayAt w top s)) : x.2.1 = ⌊s*x.1⌋ := by
        obtain ⟨j,hj,rfl⟩ := rayAt_mem w top s hx
        rfl
      have hRayZero : rayAmplitude (rayAt w top s) 0 = 0 := by
        rw [rayAmplitude_rayAt,ite_eq_left (by omega : 0 < top)]
        ext n
        simp [rayEntry]
      have hComplete := (flow_precision hRay a N hM hS hST).2
      let B : ℤ := cutoff top+120+1215*top
      have hCut (j : ℕ) : B-1215*j = jetCutoff top j := by rw [jetCutoff_eq]
      have hAmp' (j : ℕ) (hj : j ≤ N) :
          CuspAgree (B-1215*j) (rayAmplitude (rayAt w top s) j) (wallCuspAmplitude 1080 wQ s j) := by
        rw [hCut]
        exact hAmp j
      obtain ⟨_,hLower,hMatch⟩ := wallCuspFlow_precision s a hA (fun j _ ↦ hOrder j) hAmp' hS hS
        (fun j _ p ↦ CuspAgree.refl (B-1215*j) (S j p))
      refine ⟨hLower,fun j hj p ↦ ?_⟩
      have hOld := hComplete j hj p
      rw [rayExponential_eq_wallCuspFlow hRayOrder hRayZero a N S hj p] at hOld
      exact hOld.trans (hCut j ▸ hMatch j hj p)
  exact hFold (DegreeNine.slopes N) (fun s hs ↦ by
    unfold DegreeNine.slopes at hs
    simp only [Finset.mem_sort, Finset.mem_filter] at hs
    exact ⟨by linarith [hs.2.1.le],hs.2.2⟩)

end DegreeNine.Finite
