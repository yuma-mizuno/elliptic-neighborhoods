module

public import FormalNeighborhoods.DegreeNine.Cusp.Precision
public import FormalNeighborhoods.DegreeNine.Cusp.FormalRecurrence
public import FormalNeighborhoods.DegreeNine.Cusp.Series.Basic
public import FormalNeighborhoods.DegreeNine.Wall.Reduction
import FormalNeighborhoods.DegreeNine.Cusp.Polar.Envelope

/-!
# Residual equations on independent wall indices

The reduced wall entries are supported on indices divisible by three and
are invariant under the period and reflection symmetries. To compare two
reduced Laurent solutions it suffices to check their independent residual rows.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods (normalized_system_coeff)
open Function Filter Matrix
open scoped Topology Matrix

/-- The residue of the full wall index after division by three and reduction modulo the height. -/
def reducedResidue {m : ℕ} (p : Fin (9*m)) : Fin m :=
  ⟨(p.val/3)%m,Nat.mod_lt _ (by have := p.isLt; omega)⟩

/-- The independent representative of a full wall index under the shortened period and
reflection symmetries. -/
def canonicalIndex {m : ℕ} (p : Fin (9*m)) : Fin (9*m) :=
  ⟨3 * min (reducedResidue p).val (m-(reducedResidue p).val),
    by have h := (reducedResidue p).isLt
       have h' := min_le_left (reducedResidue p).val (m-(reducedResidue p).val)
       omega⟩

theorem canonicalIndex_independent {m : ℕ} (p : Fin (9*m)) :
    ∃ k ≤ m/2, (canonicalIndex p).val = 3*k := by
  let k := (reducedResidue p).val
  have hk : k < m := (reducedResidue p).isLt
  refine ⟨min k (m-k), ?_,rfl⟩
  have h₁ := min_le_left k (m-k)
  have h₂ := min_le_right k (m-k)
  omega

theorem canonicalIndex_eq_of_independent {m : ℕ} {p : Fin (9*m)}
    (h : ∃ k ≤ m/2, p.val = 3*k) : canonicalIndex p = p := by
  obtain ⟨k,hk,hp⟩ := h
  have hm : 0 < m := by have := p.isLt; omega
  have hk' : k < m := by omega
  apply Fin.ext
  change 3 * min ((p.val/3)%m) (m-((p.val/3)%m)) = p.val
  rw [hp,Nat.mul_div_cancel_left _ (by decide : 0 < 3),Nat.mod_eq_of_lt hk',
    min_eq_left (by omega)]

theorem canonicalIndex_idem {m : ℕ} (p : Fin (9*m)) : canonicalIndex (canonicalIndex p) = canonicalIndex p :=
  canonicalIndex_eq_of_independent (canonicalIndex_independent p)

theorem canonicalIndex_dvd {m : ℕ} (p : Fin (9*m)) : 3 ∣ (canonicalIndex p).val :=
  dvd_mul_right _ _

private theorem atIndex_eq_of_emod {n : ℕ} (x : Vec n) (hn : 0 < n) {p q : ℤ}
    (h : p % (n : ℤ) = q % (n : ℤ)) : atIndex x p = atIndex x q := by
  have : NeZero n := ⟨hn.ne'⟩
  have hEq : (p : ZMod n) = (q : ZMod n) := by
    apply ZMod.val_injective n
    apply Int.natCast_inj.mp
    rw [ZMod.val_intCast,ZMod.val_intCast,h]
  simp only [atIndex,dite_eq_right hn.ne',hEq]

private theorem reducedResidue_spec {m : ℕ} (τ : ℂ) (p : Fin (9*m)) :
    atIndex (g τ m) ((p.val : ℤ)/3) = g τ m (reducedResidue p) := by
  let k := reducedResidue p
  have hm : 0 < m := by have := k.isLt; omega
  rw [← atIndex_nat_lt (g τ m) k.isLt]
  apply atIndex_eq_of_emod _ hm
  rw [show (k.val : ℤ) = (p.val : ℤ)/3 % m from by
    change (((p.val/3)%m : ℕ) : ℤ) = _
    rw [Int.natCast_emod,Int.natCast_ediv]
    rfl, Int.emod_emod]

private theorem g_eq_min_reflect (τ : ℂ) (hτ : 0 < τ.im) {m : ℕ} (k : Fin m) :
    g τ m k = atIndex (g τ m) (min k.val (m-k.val) : ℕ) := by
  have hm : 0 < m := by have := k.isLt; omega
  rw [← atIndex_nat_lt (g τ m) k.isLt]
  by_cases hk : k.val ≤ m-k.val
  · rw [min_eq_left hk]
  · rw [min_eq_right (by omega)]
    rw [← (reduction τ hτ m (k.val : ℤ)).2]
    apply atIndex_eq_of_emod _ hm
    rw [Int.natCast_sub k.isLt.le]
    rw [show (m : ℤ) - k.val = -(k.val : ℤ) + (m : ℤ) by ring,Int.add_emod]
    simp

/-- A full wall entry is zero off the multiples of three and otherwise equals its independent
representative. -/
theorem wall_eq_canonical (τ : ℂ) (hτ : 0 < τ.im) {m : ℕ} (p : Fin (9*m)) :
    walls τ m p = if 3 ∣ p.val then walls τ m (canonicalIndex p) else 0 := by
  have hP := (reduction τ hτ m (p.val : ℤ)).1
  rw [atIndex_nat_lt _ p.isLt] at hP
  change walls τ m p = _ at hP
  have hdiv : ((3 : ℤ) ∣ (p.val : ℤ)) ↔ 3 ∣ p.val := Int.natCast_dvd_natCast
  by_cases hp : 3 ∣ p.val
  · rw [ite_eq_left (hdiv.mpr hp), reducedResidue_spec] at hP
    rw [ite_eq_left hp,hP]
    have hQ := (reduction τ hτ m ((canonicalIndex p).val : ℤ)).1
    rw [atIndex_nat_lt _ (canonicalIndex p).isLt] at hQ
    let k := reducedResidue p
    let n := min k.val (m-k.val)
    have hc : ((canonicalIndex p).val : ℤ) = 3 * (n : ℤ) := by
      change ((3*n : ℕ) : ℤ) = _
      push_cast
      rfl
    rw [hc,ite_eq_left (dvd_mul_right _ _),Int.mul_ediv_cancel_left _ (by decide : (3:ℤ) ≠ 0)] at hQ
    exact (g_eq_min_reflect τ hτ k).trans hQ.symm
  · rw [ite_eq_right (hdiv.not.mpr hp)] at hP
    rwa [ite_eq_right hp]

/-- A full cusp row is supported on multiples of three and is constant on the
period-and-reflection classes represented by the independent indices. -/
def CuspReduced {m : ℕ} (X : Fin (9*m) → CuspSeries) : Prop :=
  ∀ p, X p = if 3 ∣ p.val then X (canonicalIndex p) else 0

theorem cuspReduced_of_canonical {m : ℕ} (Y : Fin (9*m) → CuspSeries) :
    CuspReduced (fun p ↦ if 3 ∣ p.val then Y (canonicalIndex p) else 0) := by
  intro p
  change (if 3 ∣ p.val then Y (canonicalIndex p) else 0) =
    if 3 ∣ p.val then (if 3 ∣ (canonicalIndex p).val then Y (canonicalIndex (canonicalIndex p)) else 0) else 0
  rw [ite_eq_left (canonicalIndex_dvd p),canonicalIndex_idem]

theorem cuspWallRow_reduction {W m : ℕ} (hW : 0 < W) {X : Fin (9*m) → CuspSeries}
    (hX : ∀ p, ∃ h : RationalCusp (fun q ↦ walls (Periodic.invQParam W q) m p), h.series = X p) :
    ∃ gQ : (k : Fin m) → RationalCusp (fun q ↦ g (Periodic.invQParam W q) m k),
      (∀ p, X p = if 3 ∣ p.val then (gQ (reducedResidue p)).series else 0) ∧ CuspReduced X := by
  classical
  choose H hH using hX
  let triple (k : Fin m) : Fin (9*m) := ⟨3*k.val, by have := k.isLt; omega⟩
  have htriple (k : Fin m) : (fun q ↦ walls (Periodic.invQParam W q) m (triple k)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun q ↦ g (Periodic.invQParam W q) m k) := by
    apply Eventually.of_forall
    intro q
    change _ = atIndex (walls (Periodic.invQParam W q) m) (3*(k.val : ℤ))
    rw [show (3 : ℤ) * (k.val : ℤ) = ((3*k.val : ℕ) : ℤ) by push_cast; rfl,
      atIndex_nat_lt _ (triple k).isLt]
  let gQ (k : Fin m) := (H (triple k)).congr (htriple k)
  refine ⟨gQ,?_,?_⟩
  · intro p
    rw [← hH p]
    by_cases hp : 3 ∣ p.val
    · rw [ite_eq_left hp]
      apply RationalCusp.series_congr
      filter_upwards [eventually_cuspDisk (zero_lt_one : (0 : ℝ) < 1)] with q hq
      have hτ := invQParam_im_pos_on_disk hW le_rfl hq
      have he := (reduction (Periodic.invQParam W q) hτ m (p.val : ℤ)).1
      rw [atIndex_nat_lt _ p.isLt,ite_eq_left (show (3 : ℤ) ∣ (p.val : ℤ) from Int.natCast_dvd_natCast.mpr hp)] at he
      exact he.trans (reducedResidue_spec _ _)
    · rw [ite_eq_right hp,← show (RationalCusp.const 0).series = 0 by rw [RationalCusp.series_const]; simp]
      apply RationalCusp.series_congr
      filter_upwards [eventually_cuspDisk (zero_lt_one : (0 : ℝ) < 1)] with q hq
      have hτ := invQParam_im_pos_on_disk hW le_rfl hq
      simpa only [ite_eq_right hp,Rat.cast_zero] using wall_eq_canonical _ hτ p
  · intro p
    simp only [← hH p, ← hH (canonicalIndex p)]
    by_cases hp : 3 ∣ p.val
    · rw [ite_eq_left hp]
      apply RationalCusp.series_congr
      filter_upwards [eventually_cuspDisk (zero_lt_one : (0 : ℝ) < 1)] with q hq
      have hτ := invQParam_im_pos_on_disk hW le_rfl hq
      simpa only [ite_eq_left hp] using wall_eq_canonical _ hτ p
    · rw [ite_eq_right hp, ← show (RationalCusp.const 0).series = 0 by rw [RationalCusp.series_const]; simp]
      apply RationalCusp.series_congr
      filter_upwards [eventually_cuspDisk (zero_lt_one : (0 : ℝ) < 1)] with q hq
      have hτ := invQParam_im_pos_on_disk hW le_rfl hq
      simpa only [ite_eq_right hp,Rat.cast_zero] using wall_eq_canonical _ hτ p

theorem CuspReduced.sub {m : ℕ} {X Y : Fin (9*m) → CuspSeries}
    (hX : CuspReduced X) (hY : CuspReduced Y) : CuspReduced (X-Y) := by
  intro p
  change X p-Y p = if 3 ∣ p.val then X (canonicalIndex p)-Y (canonicalIndex p) else 0
  rw [hX p,hY p]
  split_ifs <;> simp

private theorem common_lower_order {m : ℕ} (hm : 0 < m) (Z : Fin (9*m) → CuspSeries) :
    ∃ l : ℤ, ∀ i, (l : WithTop ℤ) ≤ (Z i).orderTop := by
  classical
  let order (i : Fin (9*m)) : ℤ :=
    if h : Z i = 0 then 0 else (Z i).orderTop.untop (HahnSeries.orderTop_ne_top.mpr h)
  let s := Finset.univ.image order
  have hS : s.Nonempty := ⟨order ⟨0,by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  refine ⟨s.min' hS,?_⟩
  intro i
  have hi : s.min' hS ≤ order i := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  by_cases h : Z i = 0
  · simp [h]
  · change _ ≤ (Z i).orderTop
    rw [← WithTop.coe_untop _ (HahnSeries.orderTop_ne_top.mpr h)]
    exact_mod_cast (show s.min' hS ≤ (Z i).orderTop.untop (HahnSeries.orderTop_ne_top.mpr h) from
      by simpa only [order,dite_eq_right h] using hi)

/-- In the normalized cusp system, the residual on the independent rows alone
determines every coefficient of a reduced solution through the same cutoff. -/
theorem cuspMatrixLaurent_reduced_residual_agree {m : ℕ} [NeZero (9*m)]
    (hm : 2 ≤ m) (L : ℕ) {R Y : Fin (9*m) → CuspSeries} {B : ℤ}
    (hX : CuspReduced ((cuspMatrixLaurent L)⁻¹ *ᵥ R)) (hY : CuspReduced Y)
    (hResidual : ∀ p : Fin (9*m), (∃ k ≤ m/2, p.val = 3*k) →
      CuspAgree B ((cuspMatrixLaurent L *ᵥ Y) p) (R p)) :
    ∀ p, CuspAgree B (((cuspMatrixLaurent L)⁻¹ *ᵥ R) p) (Y p) := by
  let A := cuspMatrixLaurent (m := m) L
  let X := A⁻¹ *ᵥ R
  let Z := X-Y
  let E := R-A*ᵥ Y
  have hAX : A *ᵥ X = R := by
    change A *ᵥ (A⁻¹ *ᵥ R) = R
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (cuspMatrixLaurent_det_ne_zero hm L)),Matrix.one_mulVec]
  have hAZ : (1 + (A-1)) *ᵥ Z = E := by
    rw [show (1+(A-1)) = A by abel]
    change A *ᵥ (X-Y) = _
    rw [Matrix.mulVec_sub,hAX]
  have hZ : CuspReduced Z := hX.sub hY
  obtain ⟨l,hl⟩ := common_lower_order (by omega : 0 < m) Z
  have hzero (N : ℕ) : ∀ p n, n ≤ B → (n-l).toNat = N → (Z p).coeff n = 0 := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro p n hn hN
      by_cases h : n < l
      · exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((by exact_mod_cast h : (n : WithTop ℤ) < l).trans_le (hl p))
      rw [hZ p]
      by_cases hp : 3 ∣ p.val
      · rw [ite_eq_left hp]
        let q := canonicalIndex p
        have hE : (E q).coeff n = 0 := by
          change (R q - (A *ᵥ Y) q).coeff n = 0
          rw [HahnSeries.coeff_sub, hResidual q (canonicalIndex_independent p) n hn, sub_self]
        rw [normalized_system_coeff (cuspMatrixLaurent_residual_orderTop hm L) hl hAZ q n,hE,
          sub_eq_zero,eq_comm]
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro e hE
        obtain ⟨he,hUpper⟩ := Finset.mem_Icc.mp hE
        rw [ih (n-e-l).toNat (by omega) i (n-e) (by omega) rfl,mul_zero]
      · rw [ite_eq_right hp,HahnSeries.coeff_zero]
  intro p n hn
  have he := hzero _ p n hn rfl
  change (X p - Y p).coeff n = 0 at he
  exact sub_eq_zero.mp (by simpa only [HahnSeries.coeff_sub] using he)

theorem cuspMatrixLaurent_wall_residual_agree {W m : ℕ} [NeZero (9*m)]
    (hm : 2 ≤ m) (hW : 0 < W) (L : ℕ) {R Y : Fin (9*m) → CuspSeries} {B : ℤ}
    (hX : ∀ p, ∃ h : RationalCusp (fun q ↦ walls (Periodic.invQParam W q) m p),
      h.series = ((cuspMatrixLaurent L)⁻¹ *ᵥ R) p)
    (hY : CuspReduced Y)
    (hResidual : ∀ p : Fin (9*m), (∃ k ≤ m/2, p.val = 3*k) →
      CuspAgree B ((cuspMatrixLaurent L *ᵥ Y) p) (R p)) :
    ∀ p, CuspAgree B (((cuspMatrixLaurent L)⁻¹ *ᵥ R) p) (Y p) := by
  obtain ⟨_,_,hR⟩ := cuspWallRow_reduction hW hX
  exact cuspMatrixLaurent_reduced_residual_agree hm L hR hY hResidual

end DegreeNine
