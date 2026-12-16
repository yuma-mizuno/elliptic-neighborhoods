module

public import FormalNeighborhoods.DegreeNine.Cusp.Mode.Sum

/-!
# The rational Laurent series of a cusp germ

Each rational cusp germ determines a unique Laurent series over the rationals.
The series identifies the order at the cusp and is compatible with germ
equality, arithmetic, and finite sums.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods (rationalLaurent rationalLaurent_coeff)

open Filter TauCeti.meromorphicGerms
open scoped Topology

/-- The uniquely determined rational Laurent series of a rational cusp germ. -/
def RationalCusp.series {f : ℂ → ℂ} (h : RationalCusp f) : LaurentSeries ℚ :=
  h.choose_spec.choose

/-- The meromorphic cusp germ has the Laurent series given by the rational coefficients
of `h.series` included into `ℂ`. -/
theorem RationalCusp.series_spec {f : ℂ → ℂ} (h : RationalCusp f) (hM : MeromorphicAt f 0) :
    laurentSeries 0 (mk f hM) = rationalLaurent h.series := h.choose_spec.choose_spec

theorem rationalLaurent_injective : Function.Injective rationalLaurent := by
  intro P Q h
  apply HahnSeries.ext
  funext n
  have he := congrArg (fun R : LaurentSeries ℂ ↦ R.coeff n) h
  rw [rationalLaurent_coeff, rationalLaurent_coeff] at he
  exact_mod_cast he

theorem RationalCusp.series_eq {f : ℂ → ℂ} (h : RationalCusp f) (hM : MeromorphicAt f 0)
    {P : LaurentSeries ℚ} (hP : laurentSeries 0 (mk f hM) = rationalLaurent P) :
    h.series = P := rationalLaurent_injective ((h.series_spec hM).symm.trans hP)

theorem orderTop_rationalLaurent (P : LaurentSeries ℚ) :
    (rationalLaurent P).orderTop = P.orderTop := by
  apply le_antisymm
  · apply HahnSeries.le_orderTop_iff_forall.mpr
    intro n hn
    have h := HahnSeries.coeff_eq_zero_of_lt_orderTop hn
    rw [rationalLaurent_coeff] at h
    exact_mod_cast h
  · apply HahnSeries.le_orderTop_iff_forall.mpr
    intro n hn
    rw [rationalLaurent_coeff,HahnSeries.coeff_eq_zero_of_lt_orderTop hn,Rat.cast_zero]

theorem RationalCusp.series_orderTop {f : ℂ → ℂ} (h : RationalCusp f) :
    h.series.orderTop = meromorphicOrderAt f 0 := by
  rw [← orderTop_rationalLaurent, ← h.series_spec h.1, orderTop_laurentSeries, order_mk]

/-- Germs that agree on a punctured neighborhood of zero have the same rational Laurent series. -/
theorem RationalCusp.series_congr {f g : ℂ → ℂ} (hf : RationalCusp f) (hg : RationalCusp g)
    (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : hf.series = hg.series := by
  apply hf.series_eq hf.1
  rw [(mk_eq_mk_iff (hf := hf.1) (hg := hg.1)).mpr he]
  exact hg.series_spec hg.1

theorem RationalCusp.series_add {f g : ℂ → ℂ} (hf : RationalCusp f) (hg : RationalCusp g) :
    (hf.add hg).series = hf.series+hg.series := by
  apply (hf.add hg).series_eq (hf.1.add hg.1)
  rw [mk_add hf.1 hg.1, map_add, hf.series_spec hf.1, hg.series_spec hg.1, map_add]

theorem RationalCusp.series_mul {f g : ℂ → ℂ} (hf : RationalCusp f) (hg : RationalCusp g) :
    (hf.mul hg).series = hf.series*hg.series := by
  apply (hf.mul hg).series_eq (hf.1.mul hg.1)
  rw [mk_mul hf.1 hg.1, map_mul, hf.series_spec hf.1, hg.series_spec hg.1, map_mul]

theorem RationalCusp.series_inv {f : ℂ → ℂ} (hf : RationalCusp f) :
    hf.inv.series = hf.series⁻¹ := by
  apply hf.inv.series_eq hf.1.inv
  rw [mk_inv hf.1, map_inv₀, hf.series_spec hf.1, map_inv₀]

theorem RationalCusp.series_div {f g : ℂ → ℂ} (hf : RationalCusp f) (hg : RationalCusp g) :
    (hf.div hg).series = hf.series/hg.series := by
  let he := hf.mul hg.inv
  have h : (f*g⁻¹) =ᶠ[𝓝[≠] (0 : ℂ)] (f/g) := Eventually.of_forall fun z ↦ by simp [div_eq_mul_inv]
  rw [← he.series_congr (hf.div hg) h, hf.series_mul hg.inv, hg.series_inv, div_eq_mul_inv]

theorem RationalCusp.series_const (c : ℚ) :
    (RationalCusp.const c).series = HahnSeries.single (0 : ℤ) c := by
  apply (RationalCusp.const c).series_eq (MeromorphicAt.const _ _)
  rw [mk_const, AlgHom.commutes, LaurentSeries.algebraMap_apply]
  apply HahnSeries.ext
  funext n
  rw [rationalLaurent_coeff]
  change (HahnSeries.single 0 (c : ℂ)).coeff n = ((HahnSeries.single 0 c).coeff n : ℂ)
  simp only [HahnSeries.coeff_single]
  split_ifs <;> simp

theorem RationalCusp.series_neg {f : ℂ → ℂ} (hf : RationalCusp f) :
    hf.neg.series = -hf.series := by
  let hc := RationalCusp.const (-1)
  have he : (fun _ : ℂ ↦ ((-1 : ℚ) : ℂ))*f =ᶠ[𝓝[≠] (0 : ℂ)] -f :=
    Eventually.of_forall fun z ↦ by simp
  rw [← (hc.mul hf).series_congr hf.neg he, hc.series_mul hf]
  change (RationalCusp.const (-1)).series * hf.series = _
  rw [RationalCusp.series_const]
  simp

theorem RationalCusp.series_sub {f g : ℂ → ℂ} (hf : RationalCusp f) (hg : RationalCusp g) :
    (hf.sub hg).series = hf.series-hg.series := by
  let he := hf.add hg.neg
  have h : (f+ -g) =ᶠ[𝓝[≠] (0 : ℂ)] (f-g) := Eventually.of_forall fun z ↦ by simp [sub_eq_add_neg]
  rw [← he.series_congr (hf.sub hg) h, hf.series_add hg.neg, hg.series_neg, sub_eq_add_neg]

private theorem single_one_zpow (n : ℤ) :
    (HahnSeries.single (1 : ℤ) 1 : LaurentSeries ℂ)^n = HahnSeries.single n 1 := by
  cases n with
  | ofNat n => simp [HahnSeries.single_pow]
  | negSucc n =>
    let m : ℕ := n+1
    change (HahnSeries.single (1 : ℤ) 1 : LaurentSeries ℂ)^(-(m : ℤ)) = HahnSeries.single (-(m : ℤ)) 1
    rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul]
    rfl

theorem RationalCusp.series_coordinate_zpow (n : ℤ) :
    (RationalCusp.coordinate_zpow n).series = HahnSeries.single n 1 := by
  have hm : MeromorphicAt (fun z : ℂ ↦ (z-0)^n) 0 :=
    ((MeromorphicAt.id _).sub (.const 0 _)).zpow n
  have hmk := (coordinate_zpow_eq_mk (0 : ℂ) n).symm
  have h : laurentSeries 0 (mk _ hm) = rationalLaurent (HahnSeries.single n 1) := by
    rw [hmk, map_zpow₀, laurentSeries_coordinate, single_one_zpow]
    apply HahnSeries.ext
    funext j
    rw [rationalLaurent_coeff]
    simp only [HahnSeries.coeff_single]
    split_ifs <;> simp
  apply (RationalCusp.coordinate_zpow n).series_eq (RationalCusp.coordinate_zpow n).1
  simpa only [sub_zero] using h

theorem RationalCusp.series_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, RationalCusp (F i)) :
    (RationalCusp.finset_sum s h).series = ∑ i ∈ s.attach, (h i.val i.property).series := by
  classical
  let A (i : ι) : LaurentSeries ℚ := if hi : i ∈ s then (h i hi).series else 0
  have hA (t : Finset ι) (ht : t ⊆ s) (hT : ∀ i ∈ t, RationalCusp (F i)) :
      (RationalCusp.finset_sum t hT).series = ∑ i ∈ t, A i := by
    induction t using Finset.induction_on with
    | empty =>
      have he := (RationalCusp.const 0).series_congr (RationalCusp.finset_sum ∅ hT)
        (Eventually.of_forall fun z ↦ by simp)
      calc
        _ = (RationalCusp.const 0).series := he.symm
        _ = _ := by rw [RationalCusp.series_const, Finset.sum_empty]; simp
    | insert i t hi ih =>
      have hi' := ht (Finset.mem_insert_self i t)
      have ht' : t ⊆ s := fun j hj ↦ ht (Finset.mem_insert_of_mem hj)
      let hT' (j : ι) (hj : j ∈ t) := h j (ht' hj)
      let hR := (h i hi').add (RationalCusp.finset_sum t hT')
      have hE := hR.series_congr (RationalCusp.finset_sum (insert i t) hT)
        (Eventually.of_forall fun z ↦ by simp [Finset.sum_insert hi])
      rw [← hE, (h i hi').series_add (RationalCusp.finset_sum t hT'), ih ht' hT', Finset.sum_insert hi]
      simp only [A, dite_eq_left hi']
  rw [hA s (fun _ hx ↦ hx) h]
  exact (Finset.sum_attach s A).symm.trans (Finset.sum_congr rfl fun i _ ↦ by simp only [A, dite_eq_left i.property])

end DegreeNine
