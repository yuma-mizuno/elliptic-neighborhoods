module

public import FormalNeighborhoods.DegreeNine.Finite.Polar.Initial

/-!
# Precision of finite deck corrections

Finite residue-class sums and truncated geometric series give the positive-
weight and weight-zero corrections. Their Laurent series agree with the
formal corrections through the specified exponent.
-/

public section
noncomputable section
namespace DegreeNine.Finite

open FormalNeighborhoods.LaurentDifference

theorem positiveCorrection_precision (R : ℤ → Poly) (k L : ℕ) [NeZero k]
    (hW : (1080 : ℤ) = 2*(k : ℤ)*L) (p B : ℤ) :
    CuspAgree B (positiveCorrection R k p B).series
      (positiveCuspSeries k L (fun q ↦ (R (-q)).series) (-p)) := by
  let e := Int.divModEquiv k
  let i := (e (-p)).2
  let q := (-p)/(k : ℤ)
  let center := -((-p) % (k : ℤ))
  let c : ℤ := if q < 0 then 1 else -1
  let source (n : ℕ) := if q < 0 then center + (k*(n+1) : ℕ) else center - (k*n : ℕ)
  let shift (n : ℕ) := (L : ℤ)*(p*p-source n*source n)
  have hK : 0 < (2 : ℤ)*k := by
    have := Nat.pos_of_ne_zero (NeZero.ne k)
    positivity
  have he (n : ℕ) : (1080 : ℤ)*(p*p-source n*source n)/(2*k) = shift n := by
    rw [hW,show (2*(k : ℤ)*L)*(p*p-source n*source n) = shift n*(2*k) by dsimp [shift]; ring]
    exact Int.mul_ediv_cancel _ hK.ne'
  intro d hd
  let term (n : ℕ) := (HahnSeries.single (shift n) (c : ℚ)*(R (source n)).series : CuspSeries).coeff d
  have hFold (xs : List ℕ) :
      ((xs.foldr (fun n P ↦ (((R (source n)).shift (shift n) c 1).cut B).add P) Poly.zero).series).coeff d
        = (xs.map term).sum := by
    induction xs with
    | nil => simp
    | cons h xs ih =>
      simp only [List.foldr_cons,Poly.series_add,HahnSeries.coeff_add,ih,List.map_cons,List.sum_cons]
      have hOpt := Poly.series_cut ((R (source h)).shift (shift h) c 1) B d hd
      rw [hOpt,Poly.series_shift]
      simp only [Nat.cast_one,div_one,term]
  have hActual : positiveCorrection R k p B = (List.range q.natAbs).foldr
      (fun n P ↦ (((R (source n)).shift (shift n) c 1).cut B).add P) Poly.zero := by
    have hAction : (fun n (P : Poly) ↦
        (((R (source n)).shift (1080*(p*p-source n*source n)/(2*k)) c 1).cut B).add P) =
        (fun n P ↦ (((R (source n)).shift (shift n) c 1).cut B).add P) := by
      funext n P
      rw [he]
    change (List.range q.natAbs).foldr
      (fun n P ↦ (((R (source n)).shift (1080*(p*p-source n*source n)/(2*k)) c 1).cut B).add P) Poly.zero = _
    rw [hAction]
  rw [hActual,hFold,← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have hei : (i.val : ℤ) = (-p) % (k : ℤ) := by
    have hInv := e.symm_apply_apply (-p)
    change residueIndex k i q = -p at hInv
    rw [residueIndex,Int.divModEquiv_symm_apply] at hInv
    have he := Int.ediv_mul_add_emod (-p) (k : ℤ)
    change q*(k : ℤ)+(-p)%(k : ℤ) = -p at he
    linarith
  have hIndex (l : ℤ) : -(residueIndex k i l) = center - l*k := by
    rw [residueIndex,Int.divModEquiv_symm_apply,hei]
    dsimp [center]
    ring
  have hSingle (l : ℤ) :
      cuspMono ((L : ℤ)*(-p)^2) *
          ((R (-residueIndex k i l)).series / cuspMono ((L : ℤ)*(residueIndex k i l)^2)) =
        cuspMono ((L : ℤ)*(p*p-(-(residueIndex k i l))*(-(residueIndex k i l)))) *
          (R (-residueIndex k i l)).series := by
    change HahnSeries.single ((L : ℤ)*(-p)^2) 1 * (_ / HahnSeries.single ((L : ℤ)*(residueIndex k i l)^2) 1) =
      HahnSeries.single ((L : ℤ)*(p*p-(-(residueIndex k i l))*(-(residueIndex k i l)))) 1 * _
    rw [div_eq_mul_inv,HahnSeries.inv_single,inv_one,mul_comm (Poly.series _),← mul_assoc,
      HahnSeries.single_mul_single,one_mul]
    rw [show (L : ℤ)*(-p)^2+-((L : ℤ)*(residueIndex k i l)^2) =
      (L : ℤ)*(p*p-(-(residueIndex k i l))*(-(residueIndex k i l))) by ring]
  change _ = (cuspMono ((L : ℤ)*(-p)^2) *
    backwardsSum (fun l ↦ (R (-residueIndex k i l)).series /
      cuspMono ((L : ℤ)*(residueIndex k i l)^2)) q).coeff d
  cases hq : q with
  | ofNat n =>
    simp only [backwardsSum,mul_neg,Finset.mul_sum,HahnSeries.coeff_neg,HahnSeries.coeff_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hc : ¬ q < 0 := by rw [hq]; exact not_lt.mpr (Int.natCast_nonneg _)
    simp only [term,c,ite_eq_right hc,Int.cast_neg,Int.cast_one]
    rw [hSingle (l : ℤ),hIndex]
    have hs : source l = center - (l : ℤ)*k := by
      simp only [source,ite_eq_right hc,Nat.cast_mul]
      ring
    rw [← hs]
    change (HahnSeries.single (shift l) (-1 : ℚ)*(R (source l)).series).coeff d =
      -((HahnSeries.single (shift l) 1)*(R (source l)).series).coeff d
    rw [HahnSeries.coeff_single_mul,HahnSeries.coeff_single_mul,one_mul,neg_one_mul]
  | negSucc n =>
    simp only [Int.natAbs_negSucc,backwardsSum,Finset.mul_sum,HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hc : q < 0 := by rw [hq]; exact Int.negSucc_lt_zero _
    simp only [term,c,ite_eq_left hc,Int.cast_one]
    rw [hSingle (-(l : ℤ)-1),hIndex]
    have hs : source l = center - (-(l : ℤ)-1)*k := by
      simp only [source,ite_eq_left hc,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    rw [← hs]

theorem Poly.geometric_precision (pred : ℕ) (n c : ℤ) (s : ℕ) (hs : 0 < s) (B : ℤ) :
    CuspAgree B (Poly.geometric pred n c s B).series
      (HahnSeries.single n ((c : ℚ)/(pred+1 : ℕ)) / (1 - cuspMono (s : ℤ))) := by
  intro d hd
  let N := (B-n).toNat/s+1
  have hN : d-(N : ℤ)*s < n := by
    have hlt : (B-n).toNat < N*s := by
      dsimp [N]
      rw [Nat.add_mul]
      have h := Nat.mod_add_div (B-n).toNat s
      have h' := Nat.mod_lt (B-n).toNat hs
      rw [Nat.mul_comm s ((B-n).toNat/s)] at h
      omega
    have hlt' : (((B-n).toNat : ℕ) : ℤ) < (N : ℤ)*s := by exact_mod_cast hlt
    omega
  have hStart : (n : WithTop ℤ) ≤ (HahnSeries.single n ((c : ℚ)/(pred+1 : ℕ))).orderTop := by
    apply HahnSeries.le_orderTop_iff_forall.mpr
    intro j hj
    have hj' : j < n := by exact_mod_cast hj
    exact HahnSeries.coeff_single_of_ne hj'.ne
  rw [cuspGeo_pow_cutoff (by exact_mod_cast hs : (0 : ℤ) < s) hStart d N hN]
  unfold Poly.geometric
  by_cases hn : n ≤ B
  · rw [ite_eq_left hn]
    rw [Poly.series,Poly.eval,List.map_map]
    change (((List.range N).map (fun i ↦ HahnSeries.single (n+(s*i : ℕ)) ((c : ℚ)/(pred+1 : ℕ)))).sum :
      CuspSeries).coeff d = _
    have hCoeff (xs : List ℕ) :
        (((xs.map (fun i ↦ HahnSeries.single (n+(s*i : ℕ)) ((c : ℚ)/(pred+1 : ℕ)))).sum :
          CuspSeries).coeff d) =
          (xs.map fun (i : ℕ) ↦ (HahnSeries.single n ((c : ℚ)/(pred+1 : ℕ)) : CuspSeries).coeff (d-(i : ℤ)*s)).sum := by
      induction xs with
      | nil => simp
      | cons i xs ih =>
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,HahnSeries.coeff_add,ih]
        congr 1
        simp only [HahnSeries.coeff_single]
        have he : d = n+(s*i : ℕ) ↔ d-(i : ℤ)*s = n := by push_cast; ring_nf; omega
        by_cases h : d-(i : ℤ)*s = n
        · rw [ite_eq_left h,ite_eq_left (he.mpr h)]
        · rw [ite_eq_right h,ite_eq_right (he.not.mpr h)]
    rw [hCoeff,← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  · rw [ite_eq_right hn,Poly.series_zero,HahnSeries.coeff_zero]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ HahnSeries.coeff_single_of_ne ?_
    have hi : 0 ≤ (i : ℤ)*s := by positivity
    omega

theorem zeroCorrection_precision (R : Poly) (p B : ℤ) :
    CuspAgree B (zeroCorrection R p B).series
      (if p = 0 then 0 else R.series / (1 - cuspMono (1080*p))) := by
  by_cases hp : p = 0
  · simp only [zeroCorrection,hp,ite_true,Poly.series_zero]
    exact CuspAgree.refl _ _
  · let s := 1080*p.natAbs
    let source (x : ℤ × ℤ) := if 0 < p then x.1 else x.1+s
    let scalar (x : ℤ × ℤ) := if 0 < p then x.2 else -x.2
    let F (x : ℤ × ℤ) : CuspSeries := HahnSeries.single (source x) ((scalar x : ℚ)/R.den) / (1-cuspMono (s : ℤ))
    have hs : 0 < s := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hp)
    intro d hd
    have hFold (xs : Terms) :
        (((xs.foldr (fun x P ↦ (Poly.geometric R.pred (source x) (scalar x) s B).add P)
          Poly.zero).series)).coeff d = ((xs.map F).sum).coeff d := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.foldr_cons,Poly.series_add,HahnSeries.coeff_add,Poly.geometric_precision _ _ _ _ hs _ d hd,
          ih,List.map_cons,List.sum_cons,HahnSeries.coeff_add]
        rfl
    have hSum (xs : Terms) :
        (xs.map F).sum = if 0 < p then Poly.eval R.den xs / (1-cuspMono (1080*p))
          else -(cuspMono (s : ℤ) * (Poly.eval R.den xs / (1-cuspMono (s : ℤ)))) := by
      by_cases hh : 0 < p
      · have he : (s : ℤ) = 1080*p := by dsimp [s]; push_cast; rw [abs_of_pos hh]
        rw [ite_eq_left hh]
        induction xs with
        | nil => simp
        | cons x xs ih =>
          rcases x with ⟨n,c⟩
          simp only [Poly.eval_cons,add_div,List.map_cons,List.sum_cons,ih]
          simp only [F,source,scalar,ite_eq_left hh,he]
      · rw [ite_eq_right hh]
        induction xs with
        | nil => simp
        | cons x xs ih =>
          rcases x with ⟨n,c⟩
          have hMono : (HahnSeries.single (source (n,c)) ((scalar (n,c) : ℚ)/R.den) : CuspSeries) =
              -(cuspMono (s : ℤ) * HahnSeries.single n ((c : ℚ)/R.den)) := by
            simp only [source,scalar,ite_eq_right hh,Int.cast_neg,neg_div]
            change _ = -(HahnSeries.single (s : ℤ) (1 : ℚ) * HahnSeries.single n ((c : ℚ)/R.den))
            rw [HahnSeries.single_mul_single,one_mul,← HahnSeries.single_neg,add_comm]
          simp only [List.map_cons,List.sum_cons,Poly.eval_cons,add_div,mul_add,neg_add_rev,← ih,F,hMono]
          simp only [div_eq_mul_inv,neg_mul]
          ring
    unfold zeroCorrection
    rw [ite_eq_right hp,ite_eq_right hp]
    change (((R.terms.foldr (fun x P ↦ (Poly.geometric R.pred (source x) (scalar x) s B).add P)
      Poly.zero).series)).coeff d = _
    rw [hFold,hSum]
    by_cases hh : 0 < p
    · rw [ite_eq_left hh]
      rfl
    · have he' : (s : ℤ) = -(1080*p) := by
        dsimp [s]
        push_cast
        rw [abs_of_nonpos (by omega : p ≤ 0),mul_neg]
      have hW : (1080*p) ≠ 0 := mul_ne_zero (by decide) hp
      rw [ite_eq_right hh,he',← cuspGeo_neg_step (neg_ne_zero.mpr hW),neg_neg]
      rfl

/-- The finite pole correction agrees with the formal Laurent correction through the requested
cusp exponent. -/
theorem poleCorrection_precision {b : ℕ} (hB : 0 < b → 18*b ∣ 1080) (R : ℤ → Poly) (p B : ℤ) :
    CuspAgree B (poleCorrection R b p B).series (cuspCorrectionSeries 1080 b (fun q ↦ (R q).series) p) := by
  by_cases hb : b = 0
  · subst b
    simp only [poleCorrection,cuspCorrectionSeries,ite_true,Nat.lt_irrefl,dite_false]
    exact zeroCorrection_precision (R p) p B
  · let _ : NeZero (9*b) := ⟨by omega⟩
    obtain ⟨L,hL⟩ := hB (Nat.pos_of_ne_zero hb)
    have hLz : (1080 : ℤ) = 2*(9*b : ℕ)*L := by
      exact_mod_cast (hL.trans (show 18*b*L = 2*(9*b)*L by ring))
    have hQ : (1080 : ℕ)/(18*b) = L := by
      rw [hL,Nat.mul_div_cancel_left _ (by omega : 0 < 18*b)]
    rw [poleCorrection,ite_eq_right hb,cuspCorrectionSeries,dite_eq_left (Nat.pos_of_ne_zero hb),hQ]
    exact positiveCorrection_precision R (9*b) L hLz p B

end DegreeNine.Finite
