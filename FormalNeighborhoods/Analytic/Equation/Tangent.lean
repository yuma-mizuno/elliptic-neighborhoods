module

public import FormalNeighborhoods.Analytic.Equation.Deck
public import FormalNeighborhoods.Harmonic.Formal.Poisson
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Tangent directions of weighted equations

The equation Jacobian acts on the two tangent directions from the base derivative and the
weighted transverse Euler operator. Its covariance is suited to forming a log volume for a deck
chart.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries MvPolynomial
open scoped Matrix

private theorem derivation_series_aeval {ι : Type*} [Fintype ι]
    (D : Derivation ℂ entireSeries entireSeries) (F : ι → Series) (hF : ∀ i, Entire (F i))
    (p : MvPolynomial ι ℂ) :
    (D ⟨aeval F p,Entire.aeval_polynomial _ hF _⟩).val =
      ∑ i, aeval F (pderiv i p) * (D ⟨F i,hF i⟩).val := by
  let f (i : ι) : entireSeries := ⟨F i,hF i⟩
  have he : entireSeries.val.comp (aeval f) = aeval F := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f]
  have h (q : MvPolynomial ι ℂ) :
      aeval f q = ⟨aeval F q,Entire.aeval_polynomial _ hF _⟩ :=
    Subtype.ext (congrArg (fun E : MvPolynomial ι ℂ →ₐ[ℂ] Series ↦ E q) he)
  have hh := congrArg entireSeries.val (D.map_aeval_eq_sum f p)
  rw [h] at hh
  simp only [smul_eq_mul, map_sum] at hh
  simp_rw [map_mul, h] at hh
  exact hh

theorem dz_aeval {ι : Type*} [Fintype ι] (F : ι → Series) (hF : ∀ i, Entire (F i))
    (p : MvPolynomial ι ℂ) : dz (aeval F p) = ∑ i, aeval F (pderiv i p) * dz (F i) := by
  simpa only [coe_dzDerivation] using derivation_series_aeval dzDerivation F hF p

theorem euler_aeval {ι : Type*} [Fintype ι] (F : ι → Series) (hF : ∀ i, Entire (F i))
    (p : MvPolynomial ι ℂ) : euler (aeval F p) = ∑ i, aeval F (pderiv i p) * euler (F i) := by
  simpa only [coe_eulerDerivation] using derivation_series_aeval eulerDerivation F hF p

theorem weighted_euler_aeval {ι : Type*} [Fintype ι] (F : ι → Series)
    {p : MvPolynomial ι ℂ} {w : ι → ℕ} {n : ℕ} (hp : p.IsWeightedHomogeneous w n) :
    ∑ i, aeval F (pderiv i p) * ((w i : Series) * F i) = (n : Series) * aeval F p := by
  have he := congrArg (aeval F) hp.sum_weight_X_mul_pderiv
  simp only [map_sum,nsmul_eq_mul,map_mul,map_natCast,aeval_X] at he
  rw [← he]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem euler_X : euler (PowerSeries.X : Series) = PowerSeries.X := by
  ext i z
  rw [coeff_euler,PowerSeries.coeff_X]
  split_ifs with h
  · subst i
    simp
  · simp

private theorem dz_X : dz (PowerSeries.X : Series) = 0 := by
  ext i z
  rw [coeff_dz,PowerSeries.coeff_X]
  split_ifs <;> simp

variable {d : Data} {r k : ℕ}

namespace ThetaCone

/-- The matrix of partial derivatives of the equations with respect to the generator variables,
evaluated on their formal lifts. -/
def equationJacobian (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ) (L : Fin r → Series) :
    Matrix (Fin k) (Fin r) Series :=
  Matrix.of fun j i ↦ poleNumeratorEval L (pderiv (Sum.inr i) (G j))

/-- The two columns of derivations of the lifted generators, for the base and the weighted normal
direction. -/
def equationTangents (D : ThetaCone d r k) (L : Fin r → Series) : Matrix (Fin r) (Fin 2) Series :=
  Matrix.of fun i ↦ ![(D.w i : Series) * L i - euler (L i), dz (L i)]

/-- The equation Jacobian annihilates both tangent columns for a solution of the weighted equations.
-/
theorem equationJacobian_kills_tangents (D : ThetaCone d r k)
    {L : Fin r → Series} (eL : ∀ i, Entire (L i))
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hLG : ∀ j, poleNumeratorEval L (G j) = 0) :
    equationJacobian G L * D.equationTangents L = 0 := by
  let F : Unit ⊕ Fin r → Series := Sum.elim (fun _ ↦ PowerSeries.X) L
  have eF (l : Unit ⊕ Fin r) : Entire (F l) := by
    cases l with
    | inl l => exact Entire.X
    | inr i => exact eL i
  have hE (j : Fin k) := weighted_euler_aeval F (hg j)
  have hV (j : Fin k) := euler_aeval F eF (G j)
  have hZ (j : Fin k) := dz_aeval F eF (G j)
  have h₀ (j : Fin k) : aeval F (G j) = 0 := hLG j
  have ez : euler (0 : Series) = 0 := by
    simp [euler]
  have dz0 : dz 0 = 0 := by
    ext m z
    simp [coeff_dz]
  simp only [h₀,mul_zero,ez,dz0,F,Fintype.sum_sum_type,Fintype.sum_unique,Sum.elim_inl,
    Sum.elim_inr,coneWeights,Nat.cast_one,one_mul,euler_X,dz_X,zero_add] at hE hV hZ
  apply Matrix.ext
  intro j i
  fin_cases i
  · change (∑ l, aeval F (pderiv (Sum.inr l) (G j)) *
        ((D.w l : Series) * L l - euler (L l))) = 0
    rw [show (∑ l, aeval F (pderiv (Sum.inr l) (G j)) * ((D.w l : Series) * L l - euler (L l))) =
        (∑ l, aeval F (pderiv (Sum.inr l) (G j)) * ((D.w l : Series) * L l)) -
          (∑ l, aeval F (pderiv (Sum.inr l) (G j)) * euler (L l)) from by
      simp only [mul_sub,Finset.sum_sub_distrib]]
    exact sub_eq_zero.mpr (add_left_cancel ((hE j).trans (hV j)))
  · exact (hZ j).symm

theorem equationJacobian_leading (D : ThetaCone d r k)
    {L : Fin r → Series} (hL : ∀ i, coeff 0 (L i) = D.x i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg₀ : ∀ j, specializeNormal r (G j) = D.R j) (j : Fin k) (i : Fin r) :
    coeff 0 (equationJacobian G L j i) =
      aeval D.x (pderiv i (D.R j)) := by
  let F : Unit ⊕ Fin r → Series := Sum.elim (fun _ ↦ PowerSeries.X) L
  change coeff 0 (aeval F (pderiv (Sum.inr i) (G j))) = _
  rw [coeff_zero_polyEval]
  have hF : (fun l ↦ coeff 0 (F l)) = Sum.elim (fun _ ↦ 0) D.x := by
    funext l
    cases l with
    | inl l => change coeff 0 (PowerSeries.X : Series) = _; simp
    | inr i => exact hL i
  rw [hF,specializeNormal_eval,← pderiv_specializeNormal,hg₀]

/-- The Jacobian transforms entrywise according to the difference between the equation and generator
weights. -/
theorem equationJacobian_covariant (D : ThetaCone d r k) {L : Fin r → Series}
    (eL : ∀ i, Entire (L i)) {T : ChartMap}
    (hT : ∀ i, T.act (L i) = T.R ^ D.w i * L i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (j : Fin k) (i : Fin r) :
    T.act (equationJacobian G L j i) * T.R ^ D.w i =
      T.R ^ D.e j * equationJacobian G L j i := by
  let F : Unit ⊕ Fin r → Series := Sum.elim (fun _ ↦ PowerSeries.X) L
  have eF (l : Unit ⊕ Fin r) : Entire (F l) := by
    cases l with
    | inl l => exact Entire.X
    | inr i => exact eL i
  change Series.pull T.Z (PowerSeries.X * T.R) (aeval F (pderiv (Sum.inr i) (G j))) * T.R ^ D.w i =
    T.R ^ D.e j * aeval F (pderiv (Sum.inr i) (G j))
  rw [Series.pull_aeval_entire (coeff_zero_X_mul _) F eF]
  have hF : (fun l ↦ Series.pull T.Z (PowerSeries.X * T.R) (F l)) =
      fun l ↦ T.R ^ coneWeights D.w l * F l := by
    funext l
    cases l with
    | inl l => exact T.act_transverse.trans (by simp [F,coneWeights,mul_comm])
    | inr i => exact hT i
  rw [hF]
  by_cases h : D.w i ≤ D.e j
  · have hh : (pderiv (Sum.inr i) (G j)).IsWeightedHomogeneous (coneWeights D.w) (D.e j-D.w i) :=
      (hg j).pderiv (i := Sum.inr i) (Nat.sub_add_cancel h)
    rw [aeval_weighted_scale hh, mul_comm _ (T.R ^ D.w i), ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le h]
  · rw [pderiv_eq_zero_of_degree_lt (hg j) (Sum.inr i) (lt_of_not_ge h),map_zero,map_zero,zero_mul,mul_zero]

end ThetaCone
end FormalNeighborhoods
