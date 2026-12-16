module

public import FormalNeighborhoods.DegreeNine.Theta.Inversion

/-!
# Fourier contraction of the inverted theta multiplication kernel
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open scoped ComplexConjugate

local notation "e" => Function.Periodic.qParam 1

private abbrev conjugate {m : ℕ} (x : Vec m) : Vec m := fun k ↦ conj (x k)

private noncomputable def fftZ {m : ℕ} [NeZero m] (x : ZMod m → ℂ) : ZMod m → ℂ :=
  (Real.sqrt m : ℂ)⁻¹ • ZMod.dft x

private noncomputable def fft {m : ℕ} (x : Vec m) (k : Fin m) : ℂ :=
  letI : NeZero m := ⟨k.pos.ne'⟩
  fftZ (x ∘ (ZMod.finEquiv m).symm) (ZMod.finEquiv m k)

private theorem finEquiv_val {m : ℕ} [NeZero m] (k : Fin m) :
    ZMod.finEquiv m k = (k.val : ZMod m) := by
  have hv : (ZMod.finEquiv m k).val = k.val := by
    cases m with
    | zero => exact Fin.elim0 k
    | succ m => rfl
  rw [← hv, ZMod.natCast_zmod_val]

private theorem fft_apply {m : ℕ} (x : Vec m) (k : Fin m) :
    fft x k = (Real.sqrt m : ℂ)⁻¹ * ∑ j : Fin m, e (-(j.val : ℂ) * k.val / m) * x j := by
  have : NeZero m := ⟨k.pos.ne'⟩
  unfold fft fftZ
  simp only [Pi.smul_apply, smul_eq_mul, ZMod.dft_apply]
  rw [← (ZMod.finEquiv m).toEquiv.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
    RingEquiv.symm_apply_apply]
  congr 1
  rw [finEquiv_val k, finEquiv_val j]
  have he : -((j.val : ZMod m) * (k.val : ZMod m)) = ((-(j.val : ℤ) * k.val : ℤ) : ZMod m) := by
    push_cast
    ring
  rw [he, ZMod.stdAddChar_coe]
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Int.cast_mul, Int.cast_neg,
    Int.cast_natCast]
  congr 1
  ring

private theorem fftZ_inverse {m : ℕ} [NeZero m] (x : ZMod m → ℂ) :
    (fun k ↦ conj (fftZ (fun j ↦ conj (fftZ x j)) k)) = x := by
  have hroot : ((Real.sqrt m : ℝ) : ℂ) ^ 2 = (m : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  have hchar (j : ZMod m) : conj (ZMod.stdAddChar (-j)) = ZMod.stdAddChar j := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
      AddChar.map_neg_eq_inv, inv_inv]
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : (Real.sqrt m : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < m by exact_mod_cast hm)
  have hinv (y : ZMod m → ℂ) :
      (fun k ↦ conj (fftZ (fun j ↦ conj (y j)) k)) =
        (Real.sqrt m : ℂ) • ZMod.dft.symm y := by
    funext k
    simp only [fftZ, Pi.smul_apply, smul_eq_mul, ZMod.dft_apply, map_mul, map_inv₀,
      Complex.conj_ofReal, map_sum, hchar, starRingEnd_self_apply, ZMod.invDFT_apply]
    rw [← hroot]
    field_simp
  rw [hinv, fftZ, map_smul, LinearEquiv.symm_apply_apply, smul_smul,
    mul_inv_cancel₀ hn, one_smul]

private theorem fft_inverse {m : ℕ} (x : Vec m) : conjugate (fft (conjugate (fft x))) = x := by
  funext k
  have : NeZero m := ⟨k.pos.ne'⟩
  let r := ZMod.finEquiv m
  have htransport (y : Vec m) : (fft y ∘ r.symm) = fftZ (y ∘ r.symm) := by
    funext j
    change fftZ (y ∘ r.symm) (r (r.symm j)) = _
    rw [r.apply_symm_apply]
  have hinv := congrFun (fftZ_inverse (x ∘ r.symm)) (r k)
  change conj (fftZ (conjugate (fft x) ∘ r.symm) (r k)) = x k
  have htrans : conjugate (fft x) ∘ r.symm =
      fun j ↦ conj (fftZ (x ∘ r.symm) j) := by
    funext j
    exact congrArg (starRingEnd ℂ) (congrFun (htransport x) j)
  rw [htrans]
  simpa only [Function.comp_apply, RingEquiv.symm_apply_apply] using hinv

private def rawPair {a b : ℕ} (τ : ℂ) (x : Vec a) (y : Vec b) : Vec (a+b) :=
  fun k ↦ ∑ i : Fin a, ∑ j : Fin b, kernel τ i j k * x i * y j

private def thetaVec (τ : ℂ) (hτ : 0 < τ.im) {m : ℕ} (x : Vec m) (z : ℂ) : ℂ :=
  ∑ i : Fin m, x i * (theta τ hτ i).val z

private theorem thetaVec_injective (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) :
    Function.Injective (thetaVec τ hτ (m := m)) := by
  intro x y he
  have hs : (∑ i : Fin m, x i • theta τ hτ i) = ∑ i : Fin m, y i • theta τ hτ i := by
    apply Subtype.ext
    funext z
    simpa [thetaVec] using congrFun he z
  funext k
  let B := TauCeti.thetaSectionsBasis k.pos hτ 0 0
  have hc := DFunLike.congr_arg (B.coord k) hs
  change B.coord k (∑ i : Fin m, x i • (gaussian τ m i.val • B i)) =
    B.coord k (∑ i : Fin m, y i • (gaussian τ m i.val • B i)) at hc
  simpa [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
    mul_ite, gaussian, Function.Periodic.qParam_ne_zero] using hc

private theorem kernel_basis_product (τ : ℂ) (hτ : 0 < τ.im) {a b : ℕ}
    (i : Fin a) (j : Fin b) (z : ℂ) :
    thetaVec τ hτ (fun k ↦ kernel τ i j k) z = (theta τ hτ i).val z * (theta τ hτ j).val z := by
  let p : TauCeti.thetaSections (a+b) τ 0 0 := ⟨fun z ↦ (theta τ hτ i).val z * (theta τ hτ j).val z,
    by simpa only [add_zero] using (TauCeti.mul_mem_thetaSections
      (theta τ hτ i).property (theta τ hτ j).property)⟩
  let B := TauCeti.thetaSectionsBasis (Nat.add_pos_left i.pos b) hτ 0 0
  have hB := congrArg (fun s : TauCeti.thetaSections (a+b) τ 0 0 ↦ s.val z) (B.sum_repr p)
  change _ = p.val z
  rw [← hB]
  simp only [thetaVec, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kernel, dite_eq_left hτ]
  change (B.repr p k / gaussian τ (a+b) k.val) *
    (gaussian τ (a+b) k.val * (B k).val z) = B.repr p k * (B k).val z
  have hg : gaussian τ (a+b) k.val ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [← mul_assoc, div_mul_cancel₀ _ hg]

private theorem thetaVec_product (τ : ℂ) (hτ : 0 < τ.im) {a b : ℕ}
    (x : Vec a) (y : Vec b) (z : ℂ) :
    thetaVec τ hτ (rawPair τ x y) z = thetaVec τ hτ x z * thetaVec τ hτ y z := by
  simp only [thetaVec, rawPair, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [show ∀ k : Fin (a+b), kernel τ i j k * x i * y j * (theta τ hτ k).val z =
      x i * y j * (kernel τ i j k * (theta τ hτ k).val z) from fun k ↦ by ring]
  rw [← Finset.mul_sum]
  change x i * y j * thetaVec τ hτ (fun k ↦ kernel τ i j k) z = _
  rw [kernel_basis_product]
  ring

private theorem thetaVec_invert (τ : ℂ) (hτ : 0 < τ.im) (hτ' : 0 < (-1/τ).im) {m : ℕ}
    (x : Vec m) (z : ℂ) :
    thetaVec (-1/τ) hτ' x (z/τ) =
      J τ * e ((m : ℂ) * z^2 / (2*τ)) * thetaVec τ hτ (fft x) z := by
  simp only [thetaVec, theta_invert τ hτ hτ', fft_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [div_eq_mul_inv]
  ring

private theorem fft_rawPair_invert (τ : ℂ) (hτ : 0 < τ.im) (hτ' : 0 < (-1/τ).im) {a b : ℕ}
    (x : Vec a) (y : Vec b) :
    fft (rawPair (-1/τ) x y) = J τ • rawPair τ (fft x) (fft y) := by
  apply thetaVec_injective τ hτ (a+b)
  funext z
  have hh := thetaVec_product (-1/τ) hτ' x y (z/τ)
  simp only [thetaVec_invert τ hτ hτ'] at hh
  have he : e ((a : ℂ) * z^2 / (2*τ)) * e ((b : ℂ) * z^2 / (2*τ)) =
      e ((((a+b : ℕ) : ℂ)) * z^2 / (2*τ)) := by
    simp only [Function.Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hJ : J τ ≠ 0 := by
    have hτne : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    rw [J, sqrt_eq_exp (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτne)]
    exact Complex.exp_ne_zero _
  have hsum : ∀ c : ℂ, thetaVec τ hτ (c • rawPair τ (fft x) (fft y)) z =
      c * thetaVec τ hτ (rawPair τ (fft x) (fft y)) z := by
    intro c
    simp [thetaVec, Finset.mul_sum, smul_eq_mul, mul_assoc]
  rw [hsum]
  apply mul_left_cancel₀ (mul_ne_zero hJ (Function.Periodic.qParam_ne_zero (h := 1)
    (((a+b : ℕ) : ℂ) * z^2 / (2*τ))))
  calc
    _ = _ := hh
    _ = _ := by
      rw [thetaVec_product τ hτ, ← he]
      ring

private theorem fft_smul {m : ℕ} (c : ℂ) (x : Vec m) : fft (c • x) = c • fft x := by
  funext k
  simp only [fft_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem conjugate_rawPair {a b : ℕ} (τ : ℂ) (x : Vec a) (y : Vec b) :
    conjugate (rawPair τ x y) = pair τ (conjugate x) (conjugate y) := by
  funext k
  simp [conjugate, rawPair, pair, map_sum, map_mul]

private theorem conjugate_involutive {m : ℕ} (x : Vec m) : conjugate (conjugate x) = x := by
  funext k
  simp

private theorem fft_inverse' {m : ℕ} (x : Vec m) : fft (conjugate (fft (conjugate x))) = x := by
  have h := congrArg conjugate (fft_inverse (conjugate x))
  simpa only [conjugate_involutive] using h

private theorem pair_fft_invert (τ : ℂ) (hτ : 0 < τ.im) (hτ' : 0 < (-1/τ).im) {a b : ℕ}
    (x : Vec a) (y : Vec b) :
    pair (-1/τ) (fft x) (fft y) = conj (J τ) • fft (pair τ x y) := by
  have h := fft_rawPair_invert τ hτ hτ' (conjugate (fft x)) (conjugate (fft y))
  have h' := congrArg conjugate h
  have hc : ∀ {m : ℕ} (c : ℂ) (v : Vec m), conjugate (c • v) = conj c • conjugate v := by
    intro m c v
    funext k
    simp [conjugate, map_mul, smul_eq_mul]
  rw [hc, conjugate_rawPair, fft_inverse, fft_inverse] at h'
  have he : rawPair (-1/τ) (conjugate (fft x)) (conjugate (fft y)) =
      conjugate (pair (-1/τ) (fft x) (fft y)) := by
    have hraw := congrArg conjugate
      (conjugate_rawPair (-1/τ) (conjugate (fft x)) (conjugate (fft y)))
    simpa only [conjugate_involutive] using hraw
  rw [he] at h'
  simpa only [fft_inverse', fft_smul] using congrArg fft h'

private theorem S_eq_fft {m : ℕ} (x : Vec m) : S x = (-1 : ℂ)^(m+1) • fft x := by
  funext k
  simp only [S, fft, fftZ, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc]

theorem S_apply_exponential {m : ℕ} (x : Vec m) (k : Fin m) :
    S x k = (-1 : ℂ)^(m+1) / (Real.sqrt m : ℂ) *
      ∑ j : Fin m, e (-(k.val : ℂ) * j.val / m) * x j := by
  rw [S_eq_fft, Pi.smul_apply, smul_eq_mul, fft_apply, div_eq_mul_inv, mul_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  ring

private theorem pair_smul {a b : ℕ} (τ : ℂ) (c d : ℂ) (x : Vec a) (y : Vec b) :
    pair τ (c • x) (d • y) = (c*d) • pair τ x y := by
  funext k
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Inversion law after contraction with two arbitrary input vectors. -/
theorem pair_invert (τ : ℂ) (hτ : 0 < τ.im) {a b : ℕ} (x : Vec a) (y : Vec b) :
    pair (-1/τ) (S x) (S y) = (-conj (J τ)) • S (pair τ x y) := by
  have hτ' : 0 < (-1/τ).im := by
    have hτne : τ ≠ 0 := fun h ↦ by simp [h] at hτ
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hτ (Complex.normSq_pos.mpr hτne)
  rw [S_eq_fft, S_eq_fft, S_eq_fft, pair_smul, pair_fft_invert τ hτ hτ', smul_smul, smul_smul]
  have hsign : (-1 : ℂ)^(a+1) * (-1)^(b+1) = -(-1)^(a+b+1) := by
    rw [← pow_add, show a+1+(b+1) = (a+b+1)+1 by omega, pow_succ]
    ring
  rw [hsign]
  congr 1
  ring

/-- The shadow pairing intertwines inversion, with the finite Fourier transform and the
conjugate inversion factor at the output. -/
theorem shadow_invert {a b : ℕ} (τ : ℂ) (hτ : 0 < τ.im)
    (x : Vec a) (y : Vec b) (k : Fin (a+b)) :
    pair (-1/τ) (S x) (S y) k = (-conj (J τ)) * S (pair τ x y) k :=
  congrFun (pair_invert τ hτ x y) k

end DegreeNine
