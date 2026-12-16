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

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem gridFast_eq {N : ℕ} (h : N ≤ 5) : gridFast N = grid N := by
  interval_cases N <;> decide +kernel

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
