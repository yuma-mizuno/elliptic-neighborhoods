module

public import FormalNeighborhoods.Analytic.Equation.Tangent
import FormalNeighborhoods.Theta.Boundary.Orbits
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import FormalNeighborhoods.Naturality.Pole.Jet
import TauCeti.Analysis.Complex.Theta.Vanishing

/-!
# Invariant log volume of weighted equations

The tangent columns and a right inverse of the equation Jacobian give a determinant density. Its
covariance under the deck chart supplies the invariant log volume needed for the wall normal
form.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries
open scoped Matrix

section Matrix

variable {S α β : Type*} [CommRing S] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

private theorem det_frame_change (A' : Matrix β (α ⊕ β) S)
    (V V' : Matrix (α ⊕ β) α S) (B B' : Matrix (α ⊕ β) β S)
    (H : Matrix α α S) (W : Matrix β β S)
    (hV : V = V' * H) (hV' : A' * V' = 0) (hB' : A' * B' = 1) (hB : A' * B = W)
    (hU : IsUnit (Matrix.fromCols V' B').det) :
    (Matrix.fromCols V B).det = (Matrix.fromCols V' B').det * (H.det * W.det) := by
  let M := Matrix.fromCols V' B'
  let P := M⁻¹ * Matrix.fromCols V B
  have hP : M * P = Matrix.fromCols V B := by rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hU,Matrix.one_mul]
  have hA : A' * M = Matrix.fromCols 0 1 := by
    change A' * Matrix.fromCols V' B' = _
    rw [Matrix.mul_fromCols,hV',hB']
  have h₁ : P.toCols₁ = Matrix.fromRows H 0 := by
    change (M⁻¹ * Matrix.fromCols V B).toCols₁ = _
    rw [Matrix.mul_fromCols,Matrix.toCols₁_fromCols,hV]
    have he : M * Matrix.fromRows H (0 : Matrix β α S) = V' * H := by
      dsimp only [M]
      rw [Matrix.fromCols_mul_fromRows,Matrix.mul_zero,add_zero]
    rw [← he, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU,Matrix.one_mul]
  have h₂ : P.toCols₂.toRows₂ = W := by
    have he : A' * (M * P) = Matrix.fromCols 0 W := by rw [hP,Matrix.mul_fromCols,hB,hV,← Matrix.mul_assoc,hV',Matrix.zero_mul]
    rw [← Matrix.mul_assoc,hA,← Matrix.fromCols_toCols P,Matrix.mul_fromCols] at he
    have he' := ((Matrix.fromCols_ext_iff _ _ _ _).mp he).2
    rw [← Matrix.fromRows_toRows (P.toCols₂),Matrix.fromCols_mul_fromRows,Matrix.zero_mul,
      Matrix.one_mul,zero_add] at he'
    exact he'
  have hh : P = Matrix.fromBlocks H P.toCols₂.toRows₁ 0 W := by
    rw [← Matrix.fromCols_fromRows_eq_fromBlocks, ← h₂,Matrix.fromRows_toRows,← h₁,Matrix.fromCols_toCols]
  rw [← hP,Matrix.det_mul,hh,Matrix.det_fromBlocks_zero₂₁]

end Matrix

private def entireChartHom (T : ChartMap) : entireSeries →ₐ[ℂ] Series where
  toFun F := T.act F.val
  map_one' := T.act_one
  map_mul' F G := T.act_mul F.property G.property
  map_zero' := Series.pull_zero _ _
  map_add' F G := T.act_add F.property G.property
  commutes' c := by
    change T.act (algebraMap ℂ Series c) = _
    rw [ChartMap.act,PowerSeries.algebraMap_apply]
    exact Series.pull_scalar _ _ c

private theorem entire_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι Series) (hM : ∀ i j, Entire (M i j)) : Entire M.det := by
  let M' : Matrix ι ι entireSeries := Matrix.of fun i j ↦ ⟨M i j,hM i j⟩
  have h : (M'.det : Series) = M.det := RingHom.map_det entireSeries.val.toRingHom M'
  exact h ▸ M'.det.property

private theorem periodic_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι Series) (hM : ∀ i j, PeriodicSeries (M i j)) : PeriodicSeries M.det := by
  rw [periodicSeries_iff_evaluateSeries]
  intro z
  rw [RingHom.map_det,RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact (periodicSeries_iff_evaluateSeries _).mp (hM i j) z

private theorem ChartMap.act_matrix_det (T : ChartMap) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι Series) (hM : ∀ i j, Entire (M i j)) :
    T.act M.det = (M.map T.act).det := by
  let M' : Matrix ι ι entireSeries := Matrix.of fun i j ↦ ⟨M i j,hM i j⟩
  have h : (M'.det : Series) = M.det := RingHom.map_det entireSeries.val.toRingHom M'
  rw [← h]
  exact RingHom.map_det (entireChartHom T).toRingHom M'

private theorem ChartMap.act_matrix_mul (T : ChartMap) {ι α β : Type*} [Fintype ι]
    (A : Matrix α ι Series) (B : Matrix ι β Series)
    (hA : ∀ i j, Entire (A i j)) (hB : ∀ i j, Entire (B i j)) :
    (A * B).map T.act = A.map T.act * B.map T.act := by
  let A' : Matrix α ι entireSeries := Matrix.of fun i j ↦ ⟨A i j,hA i j⟩
  let B' : Matrix ι β entireSeries := Matrix.of fun i j ↦ ⟨B i j,hB i j⟩
  have h : (A' * B').map entireSeries.val = A * B := Matrix.map_mul
  rw [← h,Matrix.map_map]
  exact Matrix.map_mul (f := entireChartHom T)

theorem entire_periodic_inv {F : Series} (h : IsUnit F) (eF : Entire F)
    (pF : PeriodicSeries F) :
    Entire (↑h.unit⁻¹ : Series) ∧ PeriodicSeries (↑h.unit⁻¹ : Series) := by
  have hU : F * (↑h.unit⁻¹ : Series) = 1 := by
    calc
      _ = (↑h.unit : Series) * ↑h.unit⁻¹ := congrArg (· * _) h.unit_spec.symm
      _ = 1 := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
  have hOne : Entire (1 : Series) := map_one (algebraMap ℂ Series) ▸ Entire.scalar 1
  refine ⟨Entire.of_division eF h (hU.symm ▸ hOne),(periodicSeries_iff_evaluateSeries _).mpr ?_⟩
  intro z
  apply IsUnit.mul_left_cancel (h.map (evaluateSeries z))
  rw [← (periodicSeries_iff_evaluateSeries _).mp pF z, ← map_mul, hU,map_one,
    (periodicSeries_iff_evaluateSeries _).mp pF z, ← map_mul, hU,map_one]

private theorem entire_periodic_matrix_mul {ι α β : Type*} [Fintype ι]
    {A : Matrix α ι Series} {B : Matrix ι β Series}
    (hA : ∀ i j, Entire (A i j) ∧ PeriodicSeries (A i j))
    (hB : ∀ i j, Entire (B i j) ∧ PeriodicSeries (B i j)) :
    ∀ i j, Entire ((A * B) i j) ∧ PeriodicSeries ((A * B) i j) := by
  intro i j
  constructor
  · intro m z
    rw [Matrix.mul_apply, map_sum]
    exact Finset.analyticAt_sum _ fun l _ ↦ ((hA i l).1.mul (hB l j).1) m z
  · rw [periodicSeries_iff_evaluateSeries]
    intro z
    simp only [Matrix.mul_apply,map_sum,map_mul]
    exact Finset.sum_congr rfl fun l _ ↦ congrArg₂ (· * ·)
      ((periodicSeries_iff_evaluateSeries _).mp (hA i l).2 z)
      ((periodicSeries_iff_evaluateSeries _).mp (hB l j).2 z)

private theorem mul_derivation_pow {S : Type*} [CommRing S] [Algebra ℂ S]
    (D : Derivation ℂ S S) (a : S) (n : ℕ) :
    a * D (a ^ n) = (n : S) * a ^ n * D a := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Derivation.leibniz_pow]
    simp only [Nat.add_one_sub_one, nsmul_eq_mul, smul_eq_mul]
    rw [pow_succ]
    ring

private theorem mul_dz_pow {F : Series} (eF : Entire F) (n : ℕ) :
    F * dz (F^n) = (n : Series) * F^n * dz F := by
  have h := congrArg (fun U : entireSeries ↦ U.val)
    (mul_derivation_pow dzDerivation (⟨F,eF⟩ : entireSeries) n)
  simp only [Subalgebra.coe_mul,Subalgebra.coe_pow,coe_dzDerivation] at h
  exact h

private theorem mul_euler_pow {F : Series} (eF : Entire F) (n : ℕ) :
    F * euler (F^n) = (n : Series) * F^n * euler F := by
  have h := congrArg (fun U : entireSeries ↦ U.val)
    (mul_derivation_pow eulerDerivation (⟨F,eF⟩ : entireSeries) n)
  simp only [Subalgebra.coe_mul,Subalgebra.coe_pow,coe_eulerDerivation] at h
  exact h

private theorem ChartMap.act_natCast (T : ChartMap) (n : ℕ) : T.act (n : Series) = n := by
  rw [← map_natCast (algebraMap ℂ Series),ChartMap.act,PowerSeries.algebraMap_apply]
  exact Series.pull_scalar _ _ (n : ℂ)

theorem entire_natCast (n : ℕ) : Entire (n : Series) :=
  map_natCast (algebraMap ℂ Series) n ▸ Entire.scalar (n : ℂ)

private theorem euler_X_mul (F : Series) :
    euler (X * F) = X * (F + euler F) := by
  simp only [euler,Derivation.leibniz,smul_eq_mul,derivative_X,mul_one]
  ring

variable {d : Data} {r k : ℕ}

namespace ThetaCone

/-- Evaluation of the transverse constant coefficient at the given base point. -/
def valueAtZero (z : ℂ) : Series →+* ℂ := (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z).comp constantCoeff

private theorem valueAtZero_apply (z : ℂ) (F : Series) : valueAtZero z F = coeff 0 F z := by
  rw [coeff_zero_eq_constantCoeff_apply]
  rfl

private theorem entirely_periodic_natCast (n : ℕ) : PeriodicSeries (n : Series) := by
  have h : (n : Series) = C (fun _ : ℂ ↦ (n : ℂ)) := by
    rw [← map_natCast (algebraMap ℂ Series),PowerSeries.algebraMap_apply]
    rfl
  intro j z
  rw [h,coeff_C]
  split_ifs <;> rfl

theorem equationJacobian_regular {L : Fin r → Series} (eL : ∀ i, Entire (L i))
    (pL : ∀ i, PeriodicSeries (L i))
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ) (j : Fin k) (i : Fin r) :
    Entire (equationJacobian G L j i) ∧ PeriodicSeries (equationJacobian G L j i) := by
  let F : Unit ⊕ Fin r → Series := Sum.elim (fun _ ↦ PowerSeries.X) L
  exact ⟨Entire.aeval_polynomial F (by rintro (_|i); exact Entire.X; exact eL i) _,
    PeriodicSeries.aeval_polynomial F (by rintro (_|i); exact PeriodicSeries.X; exact pL i) _⟩

/-- The base-dependent matrix, regarded as constant in the transverse variable. -/
def constantMatrix (B' : ℂ → Matrix (Fin r) (Fin k) ℂ) : Matrix (Fin r) (Fin k) Series :=
  Matrix.of fun i j ↦ C (fun z ↦ B' z i j)

theorem constantMatrix_regular (B' : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (hB' : ∀ i j, Differentiable ℂ (fun z ↦ B' z i j) ∧
      Function.Periodic (fun z ↦ B' z i j) (1 : ℂ)) (i : Fin r) (j : Fin k) :
    Entire (constantMatrix B' i j) ∧ PeriodicSeries (constantMatrix B' i j) := by
    constructor
    · intro l z
      change AnalyticAt ℂ (coeff l (C (fun z ↦ B' z i j))) z
      rw [coeff_C]
      split_ifs
      · exact (hB' i j).1.analyticAt z
      · exact analyticAt_const
    · intro l z
      change coeff l (C (fun z ↦ B' z i j)) (z+1) = coeff l (C (fun z ↦ B' z i j)) z
      rw [coeff_C]
      split_ifs
      · exact (hB' i j).2 z
      · rfl
theorem equationJacobian_frame_leading (D : ThetaCone d r k)
    {L : Fin r → Series} (hL : ∀ i, coeff 0 (L i) = D.x i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ} (hg₀ : ∀ j, specializeNormal r (G j) = D.R j)
    (B' : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (hAB' : ∀ z, (Matrix.of fun j i ↦ MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x
      (MvPolynomial.pderiv i (D.R j)) z : Matrix (Fin k) (Fin r) ℂ) * B' z = 1)
    (z : ℂ) : (equationJacobian G L * constantMatrix B').map (valueAtZero z) = 1 := by
    let A := equationJacobian G L
    let B₀ := constantMatrix B'
    change (A * B₀).map (valueAtZero z) = 1
    rw [Matrix.map_mul]
    have h₁ : A.map (valueAtZero z) = Matrix.of fun j i ↦
        MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (MvPolynomial.pderiv i (D.R j)) z := by
      apply Matrix.ext
      intro j i
      change valueAtZero z (A j i) = _
      rw [valueAtZero_apply]
      exact congrFun (D.equationJacobian_leading hL hg₀ j i) z
    have h₂ : B₀.map (valueAtZero z) = B' z := by
      apply Matrix.ext
      intro j i
      change valueAtZero z (C fun w ↦ B' w j i) = _
      rw [valueAtZero_apply,coeff_zero_C]
    rw [h₁,h₂,hAB' z]
theorem invertible_frame {Q : Matrix (Fin k) (Fin k) Series}
    (hQ : ∀ z, Q.map (valueAtZero z) = 1) : IsUnit Q.det := by
  apply Series.isUnit_iff.mpr
  intro z
  rw [← valueAtZero_apply, RingHom.map_det]
  change (Q.map (valueAtZero z)).det ≠ 0
  rw [hQ,Matrix.det_one]
  exact one_ne_zero

/-- A candidate right inverse of the equation Jacobian obtained by normalizing a chosen frame of
columns. -/
def rightInverseFromFrame (A : Matrix (Fin k) (Fin r) Series)
    (B₀ : Matrix (Fin r) (Fin k) Series) (hU : IsUnit (A*B₀).det) : Matrix (Fin r) (Fin k) Series :=
  B₀ * ((↑hU.unit⁻¹ : Series) • (A*B₀).adjugate)

/-- The frame construction is a right inverse whenever the corresponding square matrix is
invertible. -/
theorem rightInverseFromFrame_spec {A : Matrix (Fin k) (Fin r) Series}
    (hA : ∀ i j, Entire (A i j) ∧ PeriodicSeries (A i j))
    {B₀ : Matrix (Fin r) (Fin k) Series} (hB₀ : ∀ i j, Entire (B₀ i j) ∧ PeriodicSeries (B₀ i j))
    (hU : IsUnit (A*B₀).det) :
    (∀ i j, Entire (rightInverseFromFrame A B₀ hU i j) ∧
      PeriodicSeries (rightInverseFromFrame A B₀ hU i j)) ∧ A * rightInverseFromFrame A B₀ hU = 1 := by
  classical
  let Q : Matrix (Fin k) (Fin k) Series := A*B₀
  have hQA (i j : Fin k) : Entire (Q i j) ∧ PeriodicSeries (Q i j) :=
    entire_periodic_matrix_mul hA hB₀ i j
  let u : Series := ↑hU.unit⁻¹
  have hu := entire_periodic_inv hU (entire_matrix_det Q fun i j ↦ (hQA i j).1)
    (periodic_matrix_det Q fun i j ↦ (hQA i j).2)
  have hAdj (i j : Fin k) : Entire (Q.adjugate i j) ∧ PeriodicSeries (Q.adjugate i j) := by
    rw [Matrix.adjugate_apply]
    have he (l m : Fin k) : Entire ((Q.updateRow j (Pi.single i 1)) l m) ∧
        PeriodicSeries ((Q.updateRow j (Pi.single i 1)) l m) := by
      by_cases h : l = j
      · subst l
        rw [Matrix.updateRow_self]
        by_cases hm : m = i
        · subst m
          rw [Pi.single_eq_same]
          exact ⟨by simpa using Entire.scalar 1, by simpa using entirely_periodic_natCast 1⟩
        · rw [Pi.single_eq_of_ne hm]
          exact ⟨Entire.zero, by simpa using entirely_periodic_natCast 0⟩
      · rw [Matrix.updateRow_ne h]
        exact hQA l m
    exact ⟨entire_matrix_det _ fun l m ↦ (he l m).1,
      periodic_matrix_det _ fun l m ↦ (he l m).2⟩
  have huQ : u * Q.det = 1 := by
    calc
      _ = (↑hU.unit⁻¹ : Series) * ↑hU.unit := congrArg (u * ·) hU.unit_spec.symm
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨entire_periodic_matrix_mul hB₀ fun i j ↦
    ⟨hu.1.mul (hAdj i j).1,hu.2.mul (hAdj i j).2⟩,?_⟩
  change A * (B₀ * (u • Q.adjugate)) = 1
  rw [← Matrix.mul_assoc,Matrix.mul_smul,show A*B₀=Q from rfl,Matrix.mul_adjugate,
    smul_smul,huQ,one_smul]

theorem exists_equationJacobian_rightInverse (D : ThetaCone d r k)
    {L : Fin r → Series} (eL : ∀ i, Entire (L i)) (pL : ∀ i, PeriodicSeries (L i))
    (hL : ∀ i, coeff 0 (L i) = D.x i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg₀ : ∀ j, specializeNormal r (G j) = D.R j) :
    ∃ B : Matrix (Fin r) (Fin k) Series,
      (∀ i j, Entire (B i j) ∧ PeriodicSeries (B i j)) ∧ equationJacobian G L * B = 1 := by
  obtain ⟨B',hB',hAB'⟩ := D.periodic_jacobian_rightInverse
  have hU := invertible_frame (D.equationJacobian_frame_leading hL hg₀ B' hAB')
  exact ⟨_,rightInverseFromFrame_spec (equationJacobian_regular eL pL G) (constantMatrix_regular B' hB') hU⟩

private def volumeTransition (T : ChartMap) : Matrix (Fin 2) (Fin 2) Series :=
  !![T.R + euler T.R, -dz T.R; -T.R * euler T.Z, T.R * dz T.Z]

private theorem volumeTransition_det (T : ChartMap) :
    (volumeTransition T).det = T.R * T.logJac := by
  simp [volumeTransition, Matrix.det_fin_two,ChartMap.logJac]
  ring

private theorem equationTangents_covariant (D : ThetaCone d r k) {L : Fin r → Series}
    (eL : ∀ i, Entire (L i)) {T : ChartMap} (eZ : Entire T.Z) (eR : Entire T.R)
    (hL : ∀ i, T.act (L i) = T.R ^ D.w i * L i) :
    (Matrix.diagonal (fun i ↦ T.R ^ D.w i) * D.equationTangents L) *
        Matrix.diagonal (fun _ : Fin 2 ↦ T.R) =
      (D.equationTangents L).map T.act * volumeTransition T := by
  apply Matrix.ext
  intro i j
  let w := D.w i
  let U := L i
  have eU : Entire U := eL i
  have eDU : Entire (derivative U) := by
    intro j z
    rw [coeff_derivative]
    change AnalyticAt ℂ (fun q ↦ coeff (j+1) U q * ((j : ℂ)+1)) z
    exact (eU (j+1) z).mul analyticAt_const
  have he : T.act (euler U) = (X * T.R) * T.act (derivative U) := by
    rw [euler,T.act_mul Entire.X eDU,T.act_transverse]
  have hdz := Series.pull_chain_entire .horizontal eZ (Entire.X.mul eR) eU (coeff_zero_X_mul _)
  have hV := Series.pull_chain_entire .vertical eZ (Entire.X.mul eR) eU (coeff_zero_X_mul _)
  change dz (T.act U) = T.act (dz U) * dz T.Z + T.act (derivative U) * dz (X * T.R) at hdz
  change derivative (T.act U) = T.act (dz U) * derivative T.Z +
    T.act (derivative U) * derivative (X * T.R) at hV
  have hdX : dz (X : Series) = 0 := by
    ext m z
    rw [coeff_dz,coeff_X]
    split_ifs <;> simp
  have hV' : T.R * euler (T.act U) =
      T.R * T.act (dz U) * euler T.Z + T.act (euler U) * (T.R + euler T.R) := by
    nth_rw 1 [euler]
    rw [hV,he,Derivation.leibniz,derivative_X,smul_eq_mul,smul_eq_mul,mul_one]
    unfold euler
    ring
  rw [dz_mul Entire.X eR, hdX, zero_mul, zero_add] at hdz
  have hd' : T.R * dz (T.act U) =
      T.R * T.act (dz U) * dz T.Z + T.act (euler U) * dz T.R := by
    rw [hdz,he]
    ring
  have hLi : T.act U = T.R ^ w * U := hL i
  rw [hLi,euler_mul,mul_add,← mul_assoc T.R, mul_euler_pow eR] at hV'
  rw [hLi,dz_mul (eR.power w) eU,mul_add,← mul_assoc T.R, mul_dz_pow eR] at hd'
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases j
  · change T.R ^ w * ((w : Series) * U - euler U) * T.R =
      T.act ((w : Series) * U - euler U) * (T.R+euler T.R) +
        T.act (dz U) * (-T.R * euler T.Z)
    rw [T.act_sub ((entire_natCast w).mul eU) eU.euler,T.act_mul (entire_natCast w) eU,
      T.act_natCast,hLi]
    linear_combination -hV'
  · change T.R ^ w * dz U * T.R = T.act ((w : Series) * U - euler U) * (-dz T.R) +
      T.act (dz U) * (T.R * dz T.Z)
    rw [T.act_sub ((entire_natCast w).mul eU) eU.euler,T.act_mul (entire_natCast w) eU,
      T.act_natCast,hLi]
    linear_combination hd'

private theorem frame_leading_nonzero (D : ThetaCone d r k)
    {L : Fin r → Series} (hL : ∀ i, coeff 0 (L i) = D.x i)
    (A : Matrix (Fin k) (Fin r) Series) (B : Matrix (Fin r) (Fin k) Series)
    (hAV : A * D.equationTangents L = 0) (hAB : A * B = 1)
    (e : Fin 2 ⊕ Fin k ≃ Fin r) (z : ℂ) :
    coeff 0 ((Matrix.fromCols ((D.equationTangents L).submatrix e id) (B.submatrix e id)).det) z ≠ 0 := by
  classical
  let V := (D.equationTangents L).submatrix e id
  let B' := B.submatrix e id
  let A' := A.submatrix id e
  let q := valueAtZero z
  let V₀ := V.map q
  let B₀ := B'.map q
  let A₀ := A'.map q
  rw [← valueAtZero_apply,RingHom.map_det]
  change ((Matrix.fromCols V B').map q).det ≠ 0
  rw [Matrix.fromCols_map]
  change (Matrix.fromCols V₀ B₀).det ≠ 0
  have hAV' : A' * V = 0 := by
    change A.submatrix id e * (D.equationTangents L).submatrix e id = 0
    rw [Matrix.submatrix_mul_equiv,hAV]
    rfl
  have hAB' : A' * B' = 1 := by
    change A.submatrix id e * B.submatrix e id = 1
    rw [Matrix.submatrix_mul_equiv,hAB]
    rfl
  have hAV₀ : A₀ * V₀ = 0 := by
    change A'.map q * V.map q = _
    rw [← Matrix.map_mul,hAV']
    exact Matrix.ext fun _ _ ↦ map_zero q
  have hAB₀ : A₀ * B₀ = 1 := by
    change A'.map q * B'.map q = _
    rw [← Matrix.map_mul,hAB']
    exact Matrix.map_one q (map_zero q) (map_one q)
  obtain ⟨i,j,hij⟩ := D.tangent_minor z
  let a : Fin 2 → Fin 2 ⊕ Fin k := ![e.symm i,e.symm j]
  let N := V₀.submatrix a id
  have hV₀ (l : Fin 2 ⊕ Fin k) (s : Fin 2) :
      V₀ l s = ![(D.w (e l) : ℂ) * D.x (e l) z, deriv (D.x (e l)) z] s := by
    change q (D.equationTangents L (e l) s) = _
    fin_cases s
    · change valueAtZero z ((D.w (e l) : Series) * L (e l) - euler (L (e l))) = _
      rw [map_sub,map_mul,map_natCast,valueAtZero_apply,valueAtZero_apply,coeff_euler,hL]
      simp
    · change valueAtZero z (dz (L (e l))) = _
      rw [valueAtZero_apply,coeff_dz,hL]
      rfl
  have hN : IsUnit N.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_fin_two]
    change V₀ (e.symm i) 0 * V₀ (e.symm j) 1 -
      V₀ (e.symm i) 1 * V₀ (e.symm j) 0 ≠ 0
    simpa [hV₀,mul_comm (deriv (D.x i) z)] using hij
  let S : Matrix (Fin 2) (Fin 2 ⊕ Fin k) ℂ := Matrix.of fun l b ↦ if a l = b then 1 else 0
  have hS : S * V₀ = N := by
    apply Matrix.ext
    intro l b
    simp [S,N,Matrix.mul_apply,ite_mul]
  let C := N⁻¹ * S
  have hCV : C * V₀ = 1 := by
    change (N⁻¹ * S) * V₀ = 1
    rw [Matrix.mul_assoc,hS,Matrix.nonsing_inv_mul _ hN]
  let C' := C - C * B₀ * A₀
  have hCV' : C' * V₀ = 1 := by
    change (C - C * B₀ * A₀) * V₀ = 1
    rw [Matrix.sub_mul,Matrix.mul_assoc (C*B₀),hAV₀,Matrix.mul_zero,sub_zero,hCV]
  have hCB' : C' * B₀ = 0 := by
    change (C - C * B₀ * A₀) * B₀ = 0
    rw [Matrix.sub_mul,Matrix.mul_assoc (C*B₀),hAB₀,Matrix.mul_one,sub_self]
  apply Matrix.det_ne_zero_of_left_inverse (B := Matrix.fromRows C' A₀)
  rw [Matrix.fromRows_mul_fromCols,hCV',hAV₀,hCB',hAB₀,Matrix.fromBlocks_one]

/-- The ordered identification of two tangential directions and the equation indices with the
generator indices. -/
def volumeIndex (D : ThetaCone d r k) : Fin 2 ⊕ Fin k ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by have := D.codim; omega))

/-- The determinant of the ordered frame consisting of the two tangent columns and a right inverse
of the equation Jacobian. -/
def equationVolumeDensity (D : ThetaCone d r k) (L : Fin r → Series)
    (B : Matrix (Fin r) (Fin k) Series) : Series :=
  (Matrix.fromCols ((D.equationTangents L).submatrix (volumeIndex D) id)
    (B.submatrix (volumeIndex D) id)).det

theorem equation_volume_density_spec (D : ThetaCone d r k)
    {L : Fin r → Series} (eL : ∀ i, Entire (L i)) (pL : ∀ i, PeriodicSeries (L i))
    (hL : ∀ i, coeff 0 (L i) = D.x i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hLG : ∀ j, poleNumeratorEval L (G j) = 0)
    {T : ChartMap} (eZ : Entire T.Z) (eR : Entire T.R) (uR : IsUnit T.R)
    (hT : ∀ i, T.act (L i) = T.R ^ D.w i * L i)
    {B : Matrix (Fin r) (Fin k) Series} (hB : ∀ i j, Entire (B i j) ∧ PeriodicSeries (B i j))
    (hAB : equationJacobian G L * B = 1) :
    let U := equationVolumeDensity D L B
    Entire U ∧ PeriodicSeries U ∧ (∀ z, coeff 0 U z ≠ 0) ∧ T.act U * T.logJac = U * T.R := by
  classical
  let e := D.volumeIndex
  let A := (equationJacobian G L).submatrix id e
  let V := (D.equationTangents L).submatrix e id
  let B₀ := B.submatrix e id
  let M := Matrix.fromCols V B₀
  let A' := A.map T.act
  let V' := V.map T.act
  let B' := B₀.map T.act
  let M' := Matrix.fromCols V' B'
  let W : Matrix (Fin 2 ⊕ Fin k) (Fin 2 ⊕ Fin k) Series :=
    Matrix.diagonal (fun i ↦ T.R ^ D.w (e i))
  let C : Matrix (Fin 2) (Fin 2) Series := Matrix.diagonal (fun _ ↦ T.R)
  let E : Matrix (Fin k) (Fin k) Series := Matrix.diagonal (fun j ↦ T.R ^ D.e j)
  have hAV : A * V = 0 := by
    change (equationJacobian G L).submatrix id e * (D.equationTangents L).submatrix e id = 0
    rw [Matrix.submatrix_mul_equiv,D.equationJacobian_kills_tangents eL hg hLG]
    rfl
  have hAB₀ : A * B₀ = 1 := by
    change (equationJacobian G L).submatrix id e * B.submatrix e id = 1
    rw [Matrix.submatrix_mul_equiv,hAB]
    rfl
  have hAr (i j) : Entire (A i j) ∧ PeriodicSeries (A i j) :=
    equationJacobian_regular eL pL G i (e j)
  have hVr (i j) : Entire (V i j) ∧ PeriodicSeries (V i j) := by
    fin_cases j
    · exact ⟨((entire_natCast _).mul (eL (e i))).sub (eL (e i)).euler,
        ((entirely_periodic_natCast _).mul (pL (e i))).sub (pL (e i)).euler⟩
    · exact ⟨(eL (e i)).dz,(pL (e i)).dz⟩
  have hBr (i j) : Entire (B₀ i j) ∧ PeriodicSeries (B₀ i j) := hB (e i) j
  have hMr (i j) : Entire (M i j) ∧ PeriodicSeries (M i j) := by
    cases j with
    | inl j => exact hVr i j
    | inr j => exact hBr i j
  have hA'V' : A' * V' = 0 := by
    change A.map T.act * V.map T.act = _
    rw [← T.act_matrix_mul A V (fun i j ↦ (hAr i j).1) (fun i j ↦ (hVr i j).1),hAV]
    exact Matrix.ext fun _ _ ↦ Series.pull_zero _ _
  have hA'B' : A' * B' = 1 := by
    change A.map T.act * B₀.map T.act = _
    rw [← T.act_matrix_mul A B₀ (fun i j ↦ (hAr i j).1) (fun i j ↦ (hBr i j).1),hAB₀]
    exact Matrix.map_one T.act (Series.pull_zero _ _) T.act_one
  have hAW : A' * W = E * A := by
    apply Matrix.ext
    intro j i
    change (A.map T.act * Matrix.diagonal (fun (i : Fin 2 ⊕ Fin k) ↦ T.R ^ D.w (e i))) j i =
      (Matrix.diagonal (fun j ↦ T.R ^ D.e j) * A) j i
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    exact D.equationJacobian_covariant eL hT hg j (e i)
  have hWVC : W * V * C = V' * volumeTransition T := by
    have hh := D.equationTangents_covariant eL eZ eR hT
    apply Matrix.ext
    intro i j
    have he := congrFun (congrFun hh (e i)) j
    change ((Matrix.diagonal (fun (i : Fin 2 ⊕ Fin k) ↦ T.R ^ D.w (e i)) * V) *
      Matrix.diagonal (fun _ : Fin 2 ↦ T.R)) i j = _
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at he ⊢
    exact he
  have hAWB : A' * (W * B₀) = E := by
    rw [← Matrix.mul_assoc,hAW,Matrix.mul_assoc,hAB₀,Matrix.mul_one]
  have hM₀ (z : ℂ) : coeff 0 M.det z ≠ 0 :=
    D.frame_leading_nonzero hL (equationJacobian G L) B
      (D.equationJacobian_kills_tangents eL hg hLG) hAB e z
  have hTdet : T.act M.det = M'.det := by
    rw [T.act_matrix_det M (fun i j ↦ (hMr i j).1)]
    exact congrArg Matrix.det (Matrix.fromCols_map V B₀ T.act)
  have hM' : IsUnit M'.det := by
    apply Series.isUnit_iff.mpr
    intro z
    rw [← hTdet]
    exact (Series.coeff_zero_pull T.Z (X*T.R) M.det z) ▸ hM₀ (coeff 0 T.Z z)
  have he := det_frame_change A' (W*V*C) V' (W*B₀) B'
    (volumeTransition T) E hWVC hA'V' hA'B' hAWB hM'
  have hBlocks : Matrix.fromCols (W * V * C) (W * B₀) =
      W * M * Matrix.fromBlocks C 0 0 (1 : Matrix (Fin k) (Fin k) Series) := by
    change Matrix.fromCols (W * V * C) (W * B₀) =
      W * Matrix.fromCols V B₀ * Matrix.fromBlocks C 0 0 (1 : Matrix (Fin k) (Fin k) Series)
    rw [Matrix.mul_fromCols,← Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.mul_fromCols,
      Matrix.fromCols_mul_fromRows,Matrix.fromCols_mul_fromRows,
      Matrix.mul_zero,Matrix.mul_zero, Matrix.mul_one,add_zero,zero_add]
  have hW : W.det = T.R ^ (∑ i, D.w i) := by
    change (Matrix.diagonal (fun (i : Fin 2 ⊕ Fin k) ↦ T.R ^ D.w (e i))).det = _
    rw [Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum, e.sum_comp D.w]
  have hE : E.det = T.R ^ (∑ j, D.e j) := by
    change (Matrix.diagonal (fun j ↦ T.R ^ D.e j)).det = _
    rw [Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum]
  have hC : C.det = T.R ^ 2 := by
    change (Matrix.diagonal (fun _ : Fin 2 ↦ T.R)).det = _
    rw [Matrix.det_diagonal,Finset.prod_const, Finset.card_univ,Fintype.card_fin]
  rw [hBlocks,Matrix.det_mul,Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,
    mul_one,hC,hW,hE,D.sum_generator_weights,volumeTransition_det,← hTdet] at he
  change Entire M.det ∧ PeriodicSeries M.det ∧ (∀ z, coeff 0 M.det z ≠ 0) ∧
    T.act M.det * T.logJac = M.det * T.R
  refine ⟨entire_matrix_det M fun i j ↦ (hMr i j).1,
    periodic_matrix_det M fun i j ↦ (hMr i j).2,hM₀,?_⟩
  apply IsUnit.mul_left_cancel ((uR.pow (∑ j, D.e j)).mul uR)
  linear_combination -he

/-- Rescale a density by the reciprocal of its transverse constant coefficient at the base origin.
-/
def normalizeVolumeDensity (U : Series) : Series :=
  algebraMap ℂ Series (coeff 0 U 0)⁻¹ * U

theorem normalizeVolumeDensity_spec {T : ChartMap}
    (hZ : coeff 0 T.Z = fun z ↦ z + d.τ)
    (hR : ∀ z, coeff 0 T.R z ≠ 0)
    {U : Series} (eU : Entire U) (pU : PeriodicSeries U) (hU : ∀ z, coeff 0 U z ≠ 0)
    (hVol : T.act U * T.logJac = U * T.R) :
    T.IsVolume (normalizeVolumeDensity U) ∧ coeff 0 (normalizeVolumeDensity U) = 1 := by
  have hJac : coeff 0 T.logJac = coeff 0 T.R := by
    have hZ' : coeff 0 (dz T.Z) = 1 := by
      funext z
      rw [coeff_dz,hZ]
      exact ((hasDerivAt_id z).add_const d.τ).deriv
    rw [ChartMap.logJac, coeff_zero_eq_constantCoeff_apply,map_sub,map_mul,map_mul,map_add]
    simp only [← coeff_zero_eq_constantCoeff_apply,coeff_euler,Nat.cast_zero,zero_mul,
      add_zero,hZ',mul_one,mul_zero,sub_zero]
  have hτ (z : ℂ) : coeff 0 U (z+d.τ) = coeff 0 U z := by
    have he := congrArg (valueAtZero z) hVol
    rw [map_mul,map_mul,valueAtZero_apply,valueAtZero_apply,valueAtZero_apply,valueAtZero_apply,hJac] at he
    change coeff 0 (Series.pull T.Z (X*T.R) U) z * coeff 0 T.R z = _ at he
    rw [Series.coeff_zero_pull,hZ] at he
    exact mul_right_cancel₀ (hR z) he
  have hTheta : coeff 0 U ∈ TauCeti.thetaSections 0 d.τ 0 0 := by
    apply TauCeti.mem_thetaSections_iff.mpr
    exact ⟨fun z ↦ (eU 0 z).differentiableAt, fun z ↦ by simpa using pU 0 z,
      fun z ↦ by simpa using hτ z⟩
  obtain ⟨a,ha⟩ := (TauCeti.mem_thetaSections_zero_iff_const d.hτ.ne' ⟨0,by simp⟩
    ⟨0,by simp⟩).mp hTheta
  have ha₀ : a ≠ 0 := by
    have h := hU 0
    rw [ha] at h
    exact h
  let b := algebraMap ℂ Series a⁻¹
  let V := b*U
  have hB : T.act b = b := by
    change Series.pull T.Z (X*T.R) (algebraMap ℂ Series a⁻¹) = algebraMap ℂ Series a⁻¹
    rw [PowerSeries.algebraMap_apply]
    exact Series.pull_scalar _ _ a⁻¹
  have h₀ : coeff 0 V = 1 := by
    change coeff 0 (b*U) = 1
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply U,ha]
    change constantCoeff (algebraMap ℂ Series a⁻¹) * (fun _ : ℂ ↦ a) = _
    rw [PowerSeries.algebraMap_apply,constantCoeff_C]
    funext z
    exact inv_mul_cancel₀ ha₀
  have pB : PeriodicSeries b := by
    intro j z
    change coeff j (algebraMap ℂ Series a⁻¹) (z+1) = coeff j (algebraMap ℂ Series a⁻¹) z
    rw [PowerSeries.algebraMap_apply,coeff_C]
    split_ifs <;> rfl
  have he : normalizeVolumeDensity U = V := by rw [normalizeVolumeDensity,ha]
  rw [he]
  refine ⟨⟨(Entire.scalar a⁻¹).mul eU,pB.mul pU,fun z ↦ ?_,?_⟩,h₀⟩
  · rw [h₀]
    exact one_ne_zero
  · change T.act (b*U) * T.logJac = b*U*T.R
    rw [T.act_mul (Entire.scalar a⁻¹) eU,hB,mul_assoc,hVol,← mul_assoc]

/-- The complete-intersection residue along the formal boundary gives an invariant
volume density with constant term one. -/
theorem exists_equationVolume (D : ThetaCone d r k)
    {L : Fin r → Series} (eL : ∀ i, Entire (L i)) (pL : ∀ i, PeriodicSeries (L i))
    (hL : ∀ i, coeff 0 (L i) = D.x i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ j, specializeNormal r (G j) = D.R j)
    (hLG : ∀ j, poleNumeratorEval L (G j) = 0)
    {T : ChartMap} (eZ : Entire T.Z) (eR : Entire T.R)
    (hZ : coeff 0 T.Z = fun z ↦ z + d.τ)
    (hR : ∀ z, coeff 0 T.R z ≠ 0)
    (hT : ∀ i, T.act (L i) = T.R ^ D.w i * L i) :
    ∃ U : Series, T.IsVolume U ∧ coeff 0 U = 1 := by
  obtain ⟨B,hB,hAB⟩ := D.exists_equationJacobian_rightInverse eL pL hL hg₀
  obtain ⟨eU,pU,hU,hVol⟩ := D.equation_volume_density_spec eL pL hL hg hLG eZ eR
    (Series.isUnit_iff.mpr hR) hT hB hAB
  exact ⟨_,normalizeVolumeDensity_spec hZ hR eU pU hU hVol⟩

end ThetaCone
end FormalNeighborhoods
