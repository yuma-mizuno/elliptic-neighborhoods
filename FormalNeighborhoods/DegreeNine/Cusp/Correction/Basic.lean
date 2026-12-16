module

public import FormalNeighborhoods.DegreeNine.Cusp.Obstruction.Basic

/-!
# Rational cusp germs and the deck equations

A rational cusp germ is meromorphic at the ramified cusp and has a Laurent
expansion with rational coefficients. The positive-weight and weight-zero
deck corrections preserve this property at the appropriate cusp widths.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods (rationalLaurent rationalLaurent_coeff)

open FormalNeighborhoods.LaurentDifference TauCeti.meromorphicGerms Filter
open scoped Topology

private abbrev rationalGerms : Subfield (TauCeti.meromorphicGerms ℂ 0) :=
  rationalLaurent.fieldRange.comap (laurentSeries (0 : ℂ)).toRingHom

/-- Meromorphic dependence on the cusp coordinate with a rational Laurent
expansion. This property depends only on the punctured germ. -/
def RationalCusp (f : ℂ → ℂ) : Prop :=
  ∃ h : MeromorphicAt f 0, ∃ P : LaurentSeries ℚ, laurentSeries 0 (mk f h) = rationalLaurent P

private theorem rationalCusp_iff_mem {f : ℂ → ℂ} (hf : MeromorphicAt f 0) :
    RationalCusp f ↔ mk f hf ∈ rationalGerms := by
  constructor
  · intro ⟨_, P, hP⟩
    exact RingHom.mem_fieldRange.mpr ⟨P, hP.symm⟩
  · intro h
    obtain ⟨P, hP⟩ := RingHom.mem_fieldRange.mp h
    exact ⟨hf, P, hP.symm⟩

theorem RationalCusp.congr {f g : ℂ → ℂ} (h : RationalCusp f)
    (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : RationalCusp g := by
  obtain ⟨hf, P, hP⟩ := h
  have hg := hf.congr he
  refine ⟨hg, P, ?_⟩
  rw [← (mk_eq_mk_iff (hf := hf) (hg := hg)).mpr he]
  exact hP

theorem RationalCusp.add {f g : ℂ → ℂ} (h : RationalCusp f) (h' : RationalCusp g) :
    RationalCusp (f+g) := by
  obtain ⟨hf, hP⟩ := h
  obtain ⟨hg, hQ⟩ := h'
  exact (rationalCusp_iff_mem (hf.add hg)).mpr (by
    rw [mk_add hf hg]
    exact rationalGerms.add_mem ((rationalCusp_iff_mem hf).mp ⟨hf,hP⟩)
      ((rationalCusp_iff_mem hg).mp ⟨hg,hQ⟩))

theorem RationalCusp.mul {f g : ℂ → ℂ} (h : RationalCusp f) (h' : RationalCusp g) :
    RationalCusp (f*g) := by
  obtain ⟨hf, hP⟩ := h
  obtain ⟨hg, hQ⟩ := h'
  exact (rationalCusp_iff_mem (hf.mul hg)).mpr (by
    rw [mk_mul hf hg]
    exact rationalGerms.mul_mem ((rationalCusp_iff_mem hf).mp ⟨hf,hP⟩)
      ((rationalCusp_iff_mem hg).mp ⟨hg,hQ⟩))

theorem RationalCusp.inv {f : ℂ → ℂ} (h : RationalCusp f) :
    RationalCusp f⁻¹ := by
  obtain ⟨hf, hP⟩ := h
  exact (rationalCusp_iff_mem hf.inv).mpr (by
    rw [mk_inv hf]
    exact rationalGerms.inv_mem ((rationalCusp_iff_mem hf).mp ⟨hf,hP⟩))

theorem RationalCusp.const (q : ℚ) : RationalCusp (fun _ ↦ (q : ℂ)) := by
  let hm : MeromorphicAt (fun _ : ℂ ↦ (q : ℂ)) 0 := MeromorphicAt.const _ _
  refine ⟨hm, HahnSeries.C q, ?_⟩
  rw [mk_const, AlgHom.commutes, LaurentSeries.algebraMap_apply]
  apply HahnSeries.ext
  funext k
  rw [rationalLaurent_coeff]
  change (HahnSeries.single 0 (q : ℂ)).coeff k = ((HahnSeries.single 0 q).coeff k : ℂ)
  simp only [HahnSeries.coeff_single]
  split_ifs <;> simp

theorem RationalCusp.neg {f : ℂ → ℂ} (h : RationalCusp f) : RationalCusp (-f) := by
  have hN := (RationalCusp.const (-1)).mul h
  convert hN using 1
  funext z
  simp

theorem RationalCusp.sub {f g : ℂ → ℂ} (h : RationalCusp f) (h' : RationalCusp g) :
    RationalCusp (f-g) := by simpa only [sub_eq_add_neg] using h.add h'.neg

theorem RationalCusp.div {f g : ℂ → ℂ} (h : RationalCusp f) (h' : RationalCusp g) :
    RationalCusp (f/g) := by simpa only [div_eq_mul_inv] using h.mul h'.inv

theorem RationalCusp.finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, RationalCusp (F i)) : RationalCusp (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    convert RationalCusp.const 0 using 1
    funext z
    simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem RationalCusp.coordinate_zpow (n : ℤ) : RationalCusp (fun z ↦ z^n) := by
  have h0 : MeromorphicAt (fun z : ℂ ↦ z-0) 0 :=
    (MeromorphicAt.id _).sub (.const 0 _)
  have hG : coordinate (0 : ℂ) ∈ rationalGerms := by
    change (laurentSeries 0 (coordinate (0 : ℂ))) ∈ rationalLaurent.fieldRange
    rw [laurentSeries_coordinate]
    refine RingHom.mem_fieldRange.mpr ⟨HahnSeries.single 1 1, ?_⟩
    apply HahnSeries.ext
    funext j
    simp only [rationalLaurent_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hZ : RationalCusp (fun z : ℂ ↦ (z-0)^n) := by
    apply (rationalCusp_iff_mem (h0.zpow n)).mpr
    have he : mk (fun z : ℂ ↦ (z-0)^n) (h0.zpow n) = coordinate 0 ^ n :=
      (coordinate_zpow_eq_mk (0 : ℂ) n).symm
    change mk (fun z : ℂ ↦ (z-0)^n) (h0.zpow n) ∈ rationalGerms
    rw [he]
    exact rationalGerms.zpow_mem hG n
  simpa only [sub_zero] using hZ

/-- The zero-degree difference solver uses a rational geometric denominator
in the ramified coordinate. -/
theorem rationalCusp_zeroCorrection {R : ℤ → ℂ → ℂ} (hr : ∀ j, RationalCusp (R j))
    (L : ℕ) (p : ℤ) :
    RationalCusp (fun z ↦ if p = 0 then 0 else R p z / (1 - z^(-(L : ℤ)*p))) := by
  by_cases hp : p = 0
  · simpa only [hp, ite_true, Rat.cast_zero] using RationalCusp.const 0
  · simp only [ite_eq_right hp]
    convert (hr p).div ((RationalCusp.const 1).sub (RationalCusp.coordinate_zpow (-(L : ℤ)*p))) using 1
    funext z
    simp

private theorem rationalCusp_backwardsSum {F : ℤ → ℂ → ℂ} (hF : ∀ j, RationalCusp (F j))
    (p : ℤ) : RationalCusp (fun z ↦ backwardsSum (fun j ↦ F j z) p) := by
  cases p with
  | ofNat n =>
    change RationalCusp (fun z ↦ -(∑ i ∈ Finset.range n, F (i : ℤ) z))
    convert (RationalCusp.finset_sum (Finset.range n) (F := fun i ↦ F i) (fun i _ ↦ hF i)).neg using 1
    funext z
    simp only [Finset.sum_apply, Pi.neg_apply]
  | negSucc n =>
    change RationalCusp (fun z ↦ ∑ i ∈ Finset.range (n+1), F (-(i : ℤ)-1) z)
    convert (RationalCusp.finset_sum (Finset.range (n+1)) (F := fun i ↦ F (-(i : ℤ)-1)) (fun i _ ↦ hF _))
      using 1
    funext z
    simp only [Finset.sum_apply]

/-- A positive-degree difference coefficient is a finite rational Laurent
combination of the coefficients in its residue class. -/
theorem rationalCusp_positiveCorrection {R : ℤ → ℂ → ℂ} (hr : ∀ j, RationalCusp (R j))
    (N : ℕ) [NeZero N] (L : ℕ) (p : ℤ) :
    let e := Int.divModEquiv N
    let w (j : ℤ) (z : ℂ) := z ^ ((L : ℤ)*j^2)
    let ρ (i : Fin N) (j : ℤ) (z : ℂ) := R (residueIndex N i j) z / w (residueIndex N i j) z
    RationalCusp (fun z ↦ w p z * backwardsSum (fun j ↦ ρ (e p).2 j z) (e p).1) := by
  intro e w ρ
  refine (RationalCusp.coordinate_zpow ((L : ℤ)*p^2)).mul
    (rationalCusp_backwardsSum (F := ρ (e p).2) ?_ (e p).1)
  intro j
  exact (hr (residueIndex N (e p).2 j)).div (RationalCusp.coordinate_zpow _)

theorem invQParam_exp_rat (W : ℕ) (hW : 0 < W) {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    Complex.exp (FormalNeighborhoods.kappa * Function.Periodic.invQParam W z * n / W) = z^n := by
  have h := Function.Periodic.qParam_right_inv (show (W : ℝ) ≠ 0 by exact_mod_cast hW.ne') hz
  conv_rhs => rw [← h, Function.Periodic.qParam, ← Complex.exp_intCast_mul]
  congr 1
  unfold FormalNeighborhoods.kappa
  push_cast
  ring

theorem rationalCusp_zeroLaurentCoeff {R : ℤ → ℂ → ℂ} (hr : ∀ j, RationalCusp (R j))
    (W : ℕ) (hW : 0 < W) (p : ℤ) :
    RationalCusp (fun z ↦ zeroLaurentCoeff (Function.Periodic.invQParam W z) (fun j ↦ R j z) p) := by
  apply (rationalCusp_zeroCorrection hr W p).congr
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  by_cases hp : p = 0
  · simp [hp, zeroLaurentCoeff]
  · rw [ite_eq_right hp, ← invQParam_exp_rat W hW hz, zeroLaurentCoeff]
    have hW' : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    congr 3
    push_cast
    field_simp

theorem gaussianWeight_invQParam (n b : ℕ) (hb : 0 < n*b) (L : ℕ) (hL : 0 < L)
    {z : ℂ} (hz : z ≠ 0) (j : ℤ) :
    gaussianWeight n b (Function.Periodic.invQParam (2*n*b*L : ℕ) z) j = z^((L : ℤ)*j^2) := by
  have hW : 0 < 2*n*b*L := by
    rw [mul_assoc 2 n b]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hb) hL
  rw [gaussianWeight, ← invQParam_exp_rat (2*n*b*L) hW hz]
  congr 1
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hb).ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hb).ne'
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp

theorem rationalCusp_positiveLaurentCoeff {R : ℤ → ℂ → ℂ} (hr : ∀ j, RationalCusp (R j))
    (n b : ℕ) [NeZero (n*b)] (L : ℕ) (hL : 0 < L) (p : ℤ) :
    RationalCusp (fun z ↦ positiveLaurentCoeff n b (Function.Periodic.invQParam (2*n*b*L : ℕ) z)
      (fun j ↦ R j z) p) := by
  apply (rationalCusp_positiveCorrection hr (n*b) L p).congr
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp only [positiveLaurentCoeff, gaussianWeight_invQParam n b (Nat.pos_of_ne_zero (NeZero.ne _)) L hL hz]

end DegreeNine
