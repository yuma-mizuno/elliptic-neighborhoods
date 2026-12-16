module

public import FormalNeighborhoods.DegreeNine.Finite.Polynomial.Basic

/-!
# Laurent semantics of finite polynomial arithmetic

A finite list with a common denominator determines a rational Laurent
series. Addition and shifts are exact, and truncation and bounded
multiplication preserve coefficients through their stated cutoff.
-/

public section
namespace DegreeNine.Finite
namespace Poly
noncomputable section

@[simp] theorem eval_nil (d : ℕ) : eval d [] = 0 := by simp [eval]

@[simp] theorem eval_cons (d : ℕ) (i a : ℤ) (xs : Terms) :
    eval d ((i,a)::xs) = HahnSeries.single i ((a : ℚ)/d) + eval d xs := by
  simp [eval]

@[simp] theorem series_zero : zero.series = 0 := eval_nil _

theorem series_of_empty {P : Poly} (h : P.terms.isEmpty) : P.series = 0 := by
  rw [Poly.series,List.isEmpty_iff.mp h,Poly.eval_nil]

@[simp] theorem series_single (i a : ℤ) : (single i a).series = HahnSeries.single i (a : ℚ) := by
  simp [series, single, den]

private theorem eval_mergeRight (d : ℕ) (i a : ℤ) (xs : Terms) (cont : Terms → Terms)
    (ih : ∀ ys, eval d (cont ys) = eval d xs + eval d ys) (ys : Terms) :
    eval d (mergeRight i a xs cont ys) = eval d ((i,a)::xs) + eval d ys := by
  induction ys with
  | nil => simp [mergeRight]
  | cons y ys h =>
    obtain ⟨j,b⟩ := y
    rw [mergeRight]
    split_ifs with h₁ h₂ h₃
    · rw [eval_cons,ih,eval_cons d i,add_assoc]
    · rw [eval_cons,h,eval_cons d j]; abel
    · have e : j = i := by omega
      subst j
      rw [ih,eval_cons,eval_cons]
      have he : (b : ℚ) = -(a : ℚ) := by exact_mod_cast (show b = -a by omega)
      rw [he,neg_div,HahnSeries.single_neg]
      abel
    · have e : j = i := by omega
      subst j
      rw [eval_cons,ih,eval_cons,eval_cons,Int.cast_add,add_div,HahnSeries.single_add]
      abel

theorem eval_merge (d : ℕ) (xs ys : Terms) : eval d (merge xs ys) = eval d xs + eval d ys := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ih => obtain ⟨i,a⟩ := x; exact eval_mergeRight d i a xs _ ih ys

private theorem eval_scaled {d e : ℕ} (hd : 0 < d) (he : 0 < e) (h : e ∣ d) (xs : Terms) :
    eval d (scaled (d/e : ℕ) xs) = eval e xs := by
  have hp : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hh : ((d/e : ℕ) : ℚ) * e = d := by exact_mod_cast Nat.div_mul_cancel h
  have hs : scaled (d/e : ℕ) xs = xs.map fun t ↦ (t.1, ((d/e : ℕ) : ℤ)*t.2) := by
    unfold scaled
    split_ifs with h₀
    · simp [h₀]
    · rfl
  rw [hs]
  clear hs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    rw [List.map_cons,eval_cons,eval_cons,ih,Int.cast_mul,Int.cast_natCast]
    congr 2
    field_simp
    linear_combination (a : ℚ) * hh

/-- The Laurent series interpretation carries finite polynomial addition to Laurent series
addition. -/
@[simp] theorem series_add (P Q : Poly) : (P.add Q).series = P.series + Q.series := by
  unfold add series
  split_ifs with hx hy he
  · rw [List.isEmpty_iff.mp hx,eval_nil,zero_add]
  · rw [List.isEmpty_iff.mp hy,eval_nil,add_zero]
  · simp only [den,he,eval_merge]
  · have hp : 0 < P.den := Nat.succ_pos _
    have hq : 0 < Q.den := Nat.succ_pos _
    have hh := Nat.lcm_pos hp hq
    have he : (⟨Nat.lcm P.den Q.den-1, merge
        (scaled (Nat.lcm P.den Q.den/P.den : ℕ) P.terms)
        (scaled (Nat.lcm P.den Q.den/Q.den : ℕ) Q.terms)⟩ : Poly).den = Nat.lcm P.den Q.den :=
      Nat.sub_add_cancel hh
    dsimp only
    rw [he,eval_merge,eval_scaled hh hp (Nat.dvd_lcm_left ..),eval_scaled hh hq (Nat.dvd_lcm_right ..)]

theorem eval_shift (d e : ℕ) (s z : ℤ) (xs : Terms) :
    eval (d*e) (xs.map fun t ↦ (s+t.1,z*t.2)) = HahnSeries.single s ((z : ℚ)/d) * eval e xs := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    obtain ⟨i,a⟩ := t
    rw [List.map_cons,eval_cons,ih,eval_cons,mul_add,HahnSeries.single_mul_single,
      Nat.cast_mul,Int.cast_mul,div_mul_div_comm]

/-- The Laurent series interpretation carries a shift to multiplication by its Laurent monomial. -/
@[simp] theorem series_shift (P : Poly) (s z : ℤ) (d : ℕ) :
    (P.shift s z d).series = HahnSeries.single s ((z : ℚ)/d) * P.series := by
  unfold shift
  split_ifs with h
  · rcases h with rfl|rfl <;> simp
  have hp := Nat.mul_pos (Nat.succ_pos P.pred) (Nat.pos_of_ne_zero (not_or.mp h).1)
  unfold series
  dsimp only [den]
  rw [Nat.sub_add_cancel (show 1 ≤ (P.pred+1)*d from hp),Nat.mul_comm,eval_shift]

theorem eval_cut (d : ℕ) (xs : Terms) (B : ℤ) :
    CuspAgree B (eval d (xs.filter fun t ↦ t.1 ≤ B)) (eval d xs) := by
  intro n hn
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨i,a⟩ := t
    by_cases h : i ≤ B
    · simp only [List.filter_cons,decide_eq_true h,↓reduceIte,eval_cons,HahnSeries.coeff_add,ih]
    · simp only [List.filter_cons,decide_eq_false h,Bool.false_eq_true,↓reduceIte,eval_cons,
        HahnSeries.coeff_add,HahnSeries.coeff_single_of_ne (show n ≠ i by omega),zero_add,ih]

/-- Truncation preserves all Laurent series coefficients through the cutoff. -/
theorem series_cut (P : Poly) (B : ℤ) : CuspAgree B (P.cut B).series P.series :=
  eval_cut P.den P.terms B

private theorem above_cut (B i a n : ℤ) (ys : Terms) (ho : increasing n ys)
    (h : B < i+n) :
    (ys.filterMap fun t ↦ if i+t.1 ≤ B then some (i+t.1,a*t.2) else none) = [] := by
  induction ys generalizing n with
  | nil => rfl
  | cons t ys ih =>
    obtain ⟨j,b⟩ := t
    simp only [increasing,Bool.and_eq_true,decide_eq_true_eq] at ho
    have hj : B < i+j := by omega
    simpa only [List.filterMap_cons,ite_eq_right (not_le.mpr hj)] using ih j ho.2 hj

private theorem translateCut_eq (B i a : ℤ) (ys : Terms) (ho : ordered ys) :
    translateCut B i a ys =
      ys.filterMap fun t ↦ if i+t.1 ≤ B then some (i+t.1,a*t.2) else none := by
  induction ys with
  | nil => rfl
  | cons t ys ih =>
    obtain ⟨j,b⟩ := t
    change increasing j ys = true at ho
    by_cases hj : i+j ≤ B
    · have htail : ordered ys := by
        cases ys with
        | nil => rfl
        | cons t ys =>
          obtain ⟨k,c⟩ := t
          exact (Bool.and_eq_true _ _ |>.mp ho).2
      simp only [translateCut,ite_eq_left hj,List.filterMap_cons,ih htail]
    · simp only [translateCut,ite_eq_right hj,List.filterMap_cons,above_cut B i a j ys ho (by omega)]

theorem convCut_eq (B : ℤ) (ys xs : Terms) (ho : ordered ys) :
    convCut B ys xs = conv B ys xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨i,a⟩ := t
    rw [convCut,translateCut_eq B i a ys ho,ih,conv]

private theorem eval_conv (B : ℤ) (d e : ℕ) (xs ys : Terms) :
    CuspAgree B (eval (d*e) (conv B ys xs)) (eval d xs * eval e ys) := by
  intro n hn
  induction xs with
  | nil => simp [conv]
  | cons t xs ih =>
    obtain ⟨i,a⟩ := t
    have h := eval_cut (d*e) (ys.map fun t ↦ (i+t.1,a*t.2)) B n hn
    rw [eval_shift] at h
    rw [conv,eval_merge,eval_cons,add_mul,HahnSeries.coeff_add,HahnSeries.coeff_add,ih]
    rw [← List.filterMap_eq_filter,List.filterMap_map] at h
    simpa only [Function.comp_def,Option.guard,decide_eq_true_eq] using congrArg (· + (eval d xs * eval e ys).coeff n) h

/-- Truncated multiplication agrees with Laurent series multiplication through the cutoff. -/
theorem series_mul (P Q : Poly) (B : ℤ) : CuspAgree B (P.mul Q B).series (P.series * Q.series) := by
  have h : (P.mul Q B).den = P.den*Q.den := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  unfold series
  rw [h]
  have e : (P.mul Q B).terms = conv B Q.terms P.terms := by
    simp only [mul]
    split
    · exact convCut_eq B _ _ ‹_›
    · rfl
  rw [e]
  exact eval_conv B _ _ _ _

end
end Poly
end DegreeNine.Finite
