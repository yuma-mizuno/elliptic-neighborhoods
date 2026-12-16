module

public import FormalNeighborhoods.DegreeNine.Plane.Boundary

/-! The two translations by three-torsion in the Gaussian theta basis. -/

@[expose] public section
noncomputable section
namespace DegreeNine
open Matrix MvPolynomial

private def extended (τ : UpperHalfPlane) (a i : ℕ) (z : ℂ) : ℂ :=
  gaussian τ a i * TauCeti.characteristicTheta a τ 0 0 i z

private theorem extended_fin (τ : UpperHalfPlane) {a : ℕ} (i : Fin a) (z : ℂ) :
    extended τ a i.val z = (theta τ τ.im_pos i).val z := by
  simp only [theta,SetLike.val_smul,Pi.smul_apply,smul_eq_mul,extended]
  erw [TauCeti.thetaSectionsBasis_apply]

private theorem extended_eq (τ : UpperHalfPlane) (a i : ℕ) (z : ℂ) :
    extended τ a i z = Complex.exp (κ * ((τ : ℂ)*i^2 / (2*a) + i*z)) *
      jacobiTheta₂ (a*z + i*(τ:ℂ)) (a*(τ:ℂ)) := by
  simp [extended, gaussian, TauCeti.characteristicTheta_apply, Function.Periodic.qParam,
    κ, mul_add, Complex.exp_add, mul_assoc]

private theorem extended_period (τ : UpperHalfPlane) {a : ℕ} (ha : 0 < a) (i : ℕ) (z : ℂ) :
    extended τ a (i+a) z = extended τ a i z := by
  simp only [extended, Nat.cast_add, TauCeti.characteristicTheta_add_natCast, gaussian,
    Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.ofReal_zero, mul_zero,
    add_zero,Int.cast_natCast,← mul_assoc,← Complex.exp_add]
  congr 2
  have hh : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp
  ring

theorem theta_shift_one_third (τ : UpperHalfPlane) {a b : ℕ} (hab : a = 3*b)
    (i : Fin a) (z : ℂ) :
    (theta τ τ.im_pos i).val (z+1/3) = Complex.exp (κ * (i.val:ℂ)/3) * (theta τ τ.im_pos i).val z := by
  have h : Function.Periodic (jacobiTheta₂ · ((a:ℂ)*τ)) 1 :=
    fun w ↦ jacobiTheta₂_add_left w _
  have he : (a:ℂ) * (z + 1/3) + i.val * τ = (a*z + i.val*τ) + b • (1:ℂ) := by
    rw [show (a:ℂ) = 3*(b:ℂ) by exact_mod_cast hab, nsmul_eq_mul]
    ring
  have hm := h.nsmul b (a*z + i.val*τ)
  change jacobiTheta₂ (a*z + i.val*τ + b • (1:ℂ)) (a*τ) = jacobiTheta₂ (a*z + i.val*τ) (a*τ) at hm
  rw [← extended_fin,← extended_fin,extended_eq,extended_eq,he,hm,← mul_assoc,← Complex.exp_add]
  congr 2
  ring

theorem theta_shift_tau_third (τ : UpperHalfPlane) {a b : ℕ} [NeZero a] (hab : a = 3*b)
    (i : Fin a) (z : ℂ) :
    Complex.exp (κ * (b:ℂ) * (z+(τ:ℂ)/6)) * (theta τ τ.im_pos i).val (z+(τ:ℂ)/3) =
      (theta τ τ.im_pos (i + Fin.ofNat a b)).val z := by
  have hb : b < a := by have := i.isLt; omega
  have he : extended τ a (i.val+b) z = extended τ a (i + Fin.ofNat a b).val z := by
    rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt hb]
    by_cases h : i.val + b < a
    · rw [Nat.mod_eq_of_lt h]
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    exact (show extended τ a (i.val+b) z = extended τ a (i.val+b-a+a) z by rw [Nat.sub_add_cancel (by omega)]).trans
      (extended_period τ i.pos _ z)
  rw [← extended_fin,← extended_fin,← he,extended_eq,extended_eq,← mul_assoc,← Complex.exp_add]
  have h : (a:ℂ) = 3*(b:ℂ) := by exact_mod_cast hab
  have hn : (b:ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  push_cast
  rw [h]
  congr 2 <;> field_simp <;> ring

/-- The diagonal matrix acting on the plane theta coordinates under translation by one third of the
first period. -/
def planeShiftOne : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (fun i : Fin 3 ↦ Complex.exp (κ * (i.val:ℂ)/3))

/-- The cyclic permutation matrix for translation by one third of the second period, up to the
common theta factor. -/
def planeShiftTau : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of (fun i j ↦ if i + 1 = j then 1 else 0)

theorem planeShiftOne_coordinates (τ : UpperHalfPlane) (z : ℂ) :
    planeShiftOne *ᵥ coordinates τ τ.im_pos z = coordinates τ τ.im_pos (z+1/3) := by
  funext i
  simp only [planeShiftOne, Matrix.mulVec_diagonal,coordinates]
  exact (theta_shift_one_third τ (b := 1) rfl i z).symm

theorem planeShiftTau_coordinates (τ : UpperHalfPlane) (z : ℂ) :
    planeShiftTau *ᵥ coordinates τ τ.im_pos z =
    Complex.exp (κ*(z+(τ:ℂ)/6)) • coordinates τ τ.im_pos (z+(τ:ℂ)/3) := by
  funext i
  have e := (theta_shift_tau_third τ (a := 3) (b := 1) rfl i z).symm
  rw [show Fin.ofNat 3 1 = 1 by decide] at e
  simpa [planeShiftTau,mulVec,dotProduct,coordinates] using e

private theorem boundary_at (τ : UpperHalfPlane) (p : PlanePolynomial) (z : ℂ) :
    planeBoundaryEval τ p z = eval (coordinates τ τ.im_pos z) p := by
  let ez : (ℂ → ℂ) →+* ℂ := Pi.evalRingHom _ z
  change (ez.comp (eval₂Hom (algebraMap ℂ (ℂ → ℂ)) (fun i z ↦ coordinates τ τ.im_pos z i))) p = _
  rw [MvPolynomial.comp_eval₂Hom]
  rfl

/-- A fixed vector of a lift of a nonzero translation is off the cubic.
Evaluating there removes the scalar ambiguity in its defining equation. -/
theorem planeEquation_translation (τ : UpperHalfPlane) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (u : ℂ) (hu : u ∉ τ.periodPair.lattice)
    (hM : ∀ z, ∃ t : ℂ, M *ᵥ coordinates τ τ.im_pos z = t • coordinates τ τ.im_pos (z+u))
    (p : Vec 3) (hp : p ≠ 0) (hfix : M *ᵥ p = p) :
    linearSubst M (planeEquation τ) = planeEquation τ := by
  have hoff : eval p (planeEquation τ) ≠ 0 := by
    intro he
    have hm : Projectivization.mk ℂ p hp ∈ Set.range (planeProjectiveCoordinates τ) := by
      rw [planeCoordinates_range]
      exact (TauCeti.complexProjectiveZeroLocus_mk_iff (d := fun _ ↦ 3)
        (fun _ ↦ planeEquation_cubic τ) _ _).mpr (fun _ ↦ he)
    obtain ⟨z,hz⟩ := hm
    obtain ⟨t,ht⟩ := hM z
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hz.symm
    have hj : Projectivization.mk ℂ p hp = planeProjectiveCoordinates τ (z+u) := by
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      exact ⟨c*t,by rw [mul_smul,← ht,← mulVec_smul,hc,hfix]⟩
    have h := (planeCoordinates_fibers τ _ _).mp (hj.symm.trans hz.symm)
    exact hu (by simpa using h)
  let F := planeEquation τ
  have hk : linearSubst M F ∈ RingHom.ker (planeBoundaryEval τ).toRingHom := by
    apply RingHom.mem_ker.mpr
    change planeBoundaryEval τ _ = 0
    funext z
    obtain ⟨t,ht⟩ := hM z
    have he : planeBoundaryEval τ (planeEquation τ) = 0 :=
      RingHom.mem_ker.mp (by rw [planeBoundaryEval_kernel]; exact Ideal.subset_span (by simp))
    rw [boundary_at, eval_linearSubst, ht, (planeEquation_cubic τ).eval_smul,
      ← boundary_at, he, Pi.zero_apply, mul_zero]
    rfl
  rw [planeBoundaryEval_kernel, Ideal.mem_span_singleton'] at hk
  obtain ⟨q,hq⟩ := hk
  have hd := weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right (f := q)
    (planeEquation_cubic τ : F.IsWeightedHomogeneous (fun _ ↦ 1) 3) (le_refl 3)
  change homogeneousComponent 3 (q * F) = homogeneousComponent 0 q * F at hd
  rw [hq, homogeneousComponent_eq_self ((planeEquation_cubic τ).linearSubst M),
    homogeneousComponent_zero] at hd
  have hc := congrArg (eval p) hd
  rw [eval_linearSubst,hfix,map_mul,eval_C] at hc
  have he : q.coeff 0 = 1 := mul_right_cancel₀ hoff (hc.symm.trans (one_mul _).symm)
  rw [he,map_one,one_mul] at hd
  exact hd

private theorem not_third (m : ℤ) : (m:ℝ) * 3 ≠ 1 := by
  intro h
  have hc : m * 3 = 1 := by exact_mod_cast h
  omega

/-- The cubic equation is invariant under the coordinate action of the real one-third period. -/
theorem planeEquation_shiftOne (τ : UpperHalfPlane) :
    linearSubst planeShiftOne (planeEquation τ) = planeEquation τ := by
  apply planeEquation_translation τ _ (1/3) _ (fun z ↦ ⟨1,by rw [one_smul,planeShiftOne_coordinates]⟩)
    ![1,0,0]
  · intro h
    simpa using congrFun h 0
  · funext i
    fin_cases i <;> simp [planeShiftOne,Matrix.mulVec_diagonal]
  · rw [PeriodPair.mem_lattice]
    rintro ⟨m,n,h⟩
    rw [UpperHalfPlane.periodPair_ω₁,UpperHalfPlane.periodPair_ω₂,mul_one] at h
    have him := congrArg Complex.im h
    simp [τ.im_pos.ne'] at him
    subst m
    have hre := congrArg Complex.re h
    norm_num [Complex.div_re] at hre
    exact not_third n (by linarith)

/-- The cubic equation is invariant under the coordinate action of one third of the complex
period. -/
theorem planeEquation_shiftTau (τ : UpperHalfPlane) :
    linearSubst planeShiftTau (planeEquation τ) = planeEquation τ := by
  apply planeEquation_translation τ _ ((τ:ℂ)/3) _
    (fun z ↦ ⟨_,planeShiftTau_coordinates τ z⟩) (fun _ ↦ 1)
  · intro h
    simpa using congrFun h 0
  · funext i
    simp [planeShiftTau,mulVec,dotProduct]
  · rw [PeriodPair.mem_lattice]
    rintro ⟨m,n,h⟩
    rw [UpperHalfPlane.periodPair_ω₁,UpperHalfPlane.periodPair_ω₂,mul_one] at h
    have him := congrArg Complex.im h
    norm_num [Complex.div_im] at him
    exact not_third m (mul_right_cancel₀ τ.im_pos.ne' (by linarith))

end DegreeNine
