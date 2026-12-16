module

public import FormalNeighborhoods.Formal.SubstitutionOrder
public import FormalNeighborhoods.Formal.Evaluation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-! Taylor substitution into local series, using the two formal variables for the
base increment and the transverse coordinate. -/
public section
noncomputable section

namespace FormalNeighborhoods.Series

open PowerSeries Filter WallConstantTerm
open scoped Topology

/-- Equality of every coefficient of two formal series after evaluation at a base point. -/
@[expose] def sameAt (z : ℂ) (F G : Series) : Prop := ∀ j, coeff j F z = coeff j G z

/-- Equality of two formal series coefficientwise on a base domain. -/
@[expose] def sameOn (U : Set ℂ) (F G : Series) : Prop := ∀ z ∈ U, sameAt z F G

/-- Holomorphicity of every coefficient of a formal series on the specified open domain. -/
@[expose] def hol (U : Set ℂ) (F : Series) : Prop := ∀ j, DifferentiableOn ℂ (coeff j F) U

private def analyticFunctions (x : ℂ) : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  neg_mem' := AnalyticAt.neg
  mul_mem' := AnalyticAt.mul

private def taylorCoeff (x : ℂ) (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f x / k.factorial

private theorem taylorCoeff_mul {x : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) (n : ℕ) :
    taylorCoeff x (f * g) n =
      ∑ p ∈ Finset.antidiagonal n, taylorCoeff x f p.1 * taylorCoeff x g p.2 := by
  rw [taylorCoeff, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac : (n.choose i : ℂ) * i.factorial * (n - i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  simp only [taylorCoeff]
  rw [← hfac]
  have hbinom : (n.choose i : ℂ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hi'
  have hi0 : (i.factorial : ℂ) ≠ 0 := by positivity
  have hj0 : ((n - i).factorial : ℂ) ≠ 0 := by positivity
  field_simp

private def taylorHom (x : ℂ) : analyticFunctions x →+* ℂ⟦X⟧ where
  toFun f := PowerSeries.mk (taylorCoeff x f)
  map_zero' := by ext n; simp [taylorCoeff]
  map_one' := by ext n; cases n <;> simp [taylorCoeff, iteratedDeriv_succ']
  map_add' f g := by
    ext n
    have hf : AnalyticAt ℂ f.val x := f.property
    have hg : AnalyticAt ℂ g.val x := g.property
    simp [taylorCoeff, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div]
  map_mul' f g := by
    ext n
    simpa only [coeff_mk, coeff_mul, Subring.coe_mul] using taylorCoeff_mul f.property g.property n

private def localSeries (x : ℂ) (F : Series)
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) x) : PowerSeries (analyticFunctions x) :=
  PowerSeries.mk fun j ↦ ⟨coeff j F, hF j⟩

private theorem analytic_coeff_mul {x : ℂ} {F G : Series}
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) x) (hG : ∀ j, AnalyticAt ℂ (coeff j G) x) (j : ℕ) :
    AnalyticAt ℂ (coeff j (F * G)) x := by
  rw [coeff_mul]
  exact Finset.analyticAt_sum _ fun p _ ↦ (hF p.1).mul (hG p.2)

private theorem localSeries_mul {x : ℂ} {F G : Series}
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) x) (hG : ∀ j, AnalyticAt ℂ (coeff j G) x) :
    localSeries x (F * G) (analytic_coeff_mul hF hG) = localSeries x F hF * localSeries x G hG := by
  apply PowerSeries.ext
  intro j
  apply Subtype.ext
  simp only [localSeries, coeff_mul, coeff_mk]
  change _ = (analyticFunctions x).subtype (∑ p ∈ Finset.antidiagonal j, _)
  rw [map_sum]
  rfl

private def taylorSeries (x : ℂ) (F : Series)
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) x) : MvPowerSeries (Option Unit) ℂ :=
  (MvPowerSeries.optionEquivLeft Unit ℂ).symm (PowerSeries.map (taylorHom x) (localSeries x F hF))

private theorem taylorSeries_mul {x : ℂ} {F G : Series}
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) x) (hG : ∀ j, AnalyticAt ℂ (coeff j G) x) :
    taylorSeries x (F * G) (analytic_coeff_mul hF hG) = taylorSeries x F hF * taylorSeries x G hG := by
  unfold taylorSeries
  rw [localSeries_mul hF hG, map_mul, map_mul]

private theorem some_eq_single (p : Option Unit →₀ ℕ) :
    p.some = Finsupp.single () (p (some ())) :=
  Finsupp.ext fun () ↦ by simp

private theorem coeff_taylorSeries {x : ℂ} {F : Series}
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) x) (p : Option Unit →₀ ℕ) :
    MvPowerSeries.coeff p (taylorSeries x F hF) =
      taylorCoeff x (coeff (p none) F) (p (some ())) := by
  conv_lhs => rw [← Finsupp.optionElim_some p, ← MvPowerSeries.coeff_coeff_optionEquivLeft]
  rw [taylorSeries, AlgEquiv.apply_symm_apply, coeff_map, localSeries, coeff_mk, taylorHom]
  rw [some_eq_single]
  change coeff (p (some ())) (PowerSeries.mk (taylorCoeff x (coeff (p none) F))) = _
  rw [coeff_mk]

private def substitution (P V : ℂ⟦X⟧) : Option Unit → ℂ⟦X⟧ :=
  fun i ↦ i.elim V (fun _ ↦ P)

private theorem hasSubst_substitution {P V : ℂ⟦X⟧} (hP : coeff 0 P = 0)
    (hV : coeff 0 V = 0) : MvPowerSeries.HasSubst (substitution P V) where
  const_coeff i := by
    have h : IsNilpotent (0 : ℂ) := ⟨1, pow_one _⟩
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← Finsupp.single_zero ()]
    change IsNilpotent (coeff 0 (substitution P V i))
    cases i <;> simpa only [substitution, Option.elim_none, Option.elim_some, hP, hV] using h
  coeff_zero _ := Set.toFinite _

private theorem substitution_monomial (P V : ℂ⟦X⟧) (p : Option Unit →₀ ℕ) :
    (p.prod fun i n ↦ substitution P V i ^ n) = P ^ p (some ()) * V ^ p none := by
  rw [Finsupp.prod_option_index _ _ (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _), mul_comm]
  rw [some_eq_single, Finsupp.prod_single_index]
  · rfl
  · exact pow_zero _

private def triangularIndices (m : ℕ) : Finset ((_ : ℕ) × ℕ) :=
  (Finset.range (m + 1)).sigma fun j ↦ Finset.range (m + 1 - j)

private def substitutionIndex : ((_ : ℕ) × ℕ) ↪ (Option Unit →₀ ℕ) where
  toFun p := (Finsupp.single () p.2).optionElim p.1
  inj' := by
    intro p q h
    obtain ⟨j, k⟩ := p
    obtain ⟨j', k'⟩ := q
    have hj := congrArg (fun p : Option Unit →₀ ℕ ↦ p none) h
    have hk := congrArg (fun p : Option Unit →₀ ℕ ↦ p (some ())) h
    simp at hj hk
    simp [hj, hk]

private theorem substitutionIndex_none (p : (_ : ℕ) × ℕ) : substitutionIndex p none = p.1 := by
  change (Finsupp.single () p.2).optionElim p.1 none = _
  simp

private theorem substitutionIndex_some (p : (_ : ℕ) × ℕ) :
    substitutionIndex p (some ()) = p.2 := by
  change (Finsupp.single () p.2).optionElim p.1 (some ()) = _
  simp

private theorem mem_triangularIndices {m : ℕ} {p : Option Unit →₀ ℕ} :
    p ∈ (triangularIndices m).map substitutionIndex ↔ p none + p (some ()) ≤ m := by
  constructor
  · rintro hp
    obtain ⟨⟨j, k⟩, hmem, rfl⟩ := Finset.mem_map.mp hp
    simp [triangularIndices] at hmem
    rw [substitutionIndex_none, substitutionIndex_some]
    change j + k ≤ m
    omega
  · intro hp
    refine Finset.mem_map.mpr ⟨⟨p none, p (some ())⟩, ?_, ?_⟩
    · simp [triangularIndices]
      omega
    · ext i
      cases i with
      | none => rw [substitutionIndex_none]
      | some u => cases u; rw [substitutionIndex_some]

private theorem order_pow_of_coeff_zero {P : ℂ⟦X⟧} (hP : coeff 0 P = 0) (k : ℕ) :
    AgreeBelow k (P ^ k) 0 :=
  agreeBelow_zero_iff_le_order.mpr
    (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k
      (by simpa only [coeff_zero_eq_constantCoeff] using hP))

private theorem coeff_subst_taylorSeries {x : ℂ} {F : Series}
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) x)
    {P V : ℂ⟦X⟧} (hP : coeff 0 P = 0) (hV : coeff 0 V = 0) (m : ℕ) :
    coeff m (MvPowerSeries.subst (substitution P V) (taylorSeries x F hF)) =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1 - j),
        taylorCoeff x (coeff j F) k * coeff m (P ^ k * V ^ j) := by
  change MvPowerSeries.coeff (Finsupp.single () m)
    (MvPowerSeries.subst (substitution P V) (taylorSeries x F hF)) = _
  rw [MvPowerSeries.coeff_subst (hasSubst_substitution hP hV)]
  simp only [coeff_taylorSeries, substitution_monomial, smul_eq_mul]
  change (∑ᶠ p : Option Unit →₀ ℕ,
    taylorCoeff x (coeff (p none) F) (p (some ())) * coeff m (P ^ p (some ()) * V ^ p none)) = _
  rw [finsum_eq_sum_of_support_subset (s := (triangularIndices m).map substitutionIndex),
    Finset.sum_map, triangularIndices, Finset.sum_sigma']
  · simp only [substitutionIndex_none, substitutionIndex_some]
  · intro p hp
    by_contra hmem
    change p ∉ (triangularIndices m).map substitutionIndex at hmem
    have hlt : m < p (some ()) + p none := by
      rw [mem_triangularIndices] at hmem
      omega
    rw [Function.mem_support, order_mul (order_pow_of_coeff_zero hP _) (order_pow_of_coeff_zero hV _)
      m hlt, map_zero, mul_zero] at hp
    exact hp rfl

private theorem evaluateSeries_pull {Z V F : Series} {z : ℂ} (hV : coeff 0 V z = 0)
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) (coeff 0 Z z)) :
    evaluateSeries z (pull Z V F) =
      MvPowerSeries.subst
        (substitution (evaluateSeries z (Z - C (coeff 0 Z))) (evaluateSeries z V))
        (taylorSeries (coeff 0 Z z) F hF) := by
  have hP : coeff 0 (evaluateSeries z (Z - C (coeff 0 Z))) = 0 := by
    rw [coeff_evaluateSeries, map_sub, coeff_zero_C]
    exact sub_self _
  apply PowerSeries.ext
  intro m
  rw [coeff_evaluateSeries, coeff_subst_taylorSeries hF hP (by simpa only [coeff_evaluateSeries] using hV)]
  simp only [pull, coeff_mk, taylorCoeff, ← map_pow, ← map_mul, coeff_evaluateSeries]

/-- Taylor substitution preserves products at each point where the input coefficients are
analytic at the base image and the transverse image has zero constant coefficient. -/
theorem pull_mul_at {Z V F G : Series} {z : ℂ} (hV : coeff 0 V z = 0)
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) (coeff 0 Z z))
    (hG : ∀ j, AnalyticAt ℂ (coeff j G) (coeff 0 Z z)) :
    sameAt z (pull Z V (F * G)) (pull Z V F * pull Z V G) := by
  have hP : coeff 0 (evaluateSeries z (Z - C (coeff 0 Z))) = 0 := by
    rw [coeff_evaluateSeries, map_sub, coeff_zero_C]
    exact sub_self _
  have hV' : coeff 0 (evaluateSeries z V) = 0 := by rwa [coeff_evaluateSeries]
  have h := hasSubst_substitution hP hV'
  have hEq : evaluateSeries z (pull Z V (F * G)) = evaluateSeries z (pull Z V F * pull Z V G) := by
    rw [map_mul, evaluateSeries_pull hV (analytic_coeff_mul hF hG), evaluateSeries_pull hV hF,
      evaluateSeries_pull hV hG, taylorSeries_mul hF hG, MvPowerSeries.subst_mul h]
  intro m
  simpa only [coeff_evaluateSeries] using congrArg (coeff m) hEq

/-- Multiplicativity over an open set in the source of the coefficient functions. The base
map is evaluated on the target set, where only its image is required to lie in the open set. -/
theorem pull_mul {U W : Set ℂ} {Z V F G : Series} (hU : IsOpen U)
    (hZ : Set.MapsTo (coeff 0 Z) W U) (hV : ∀ z ∈ W, coeff 0 V z = 0)
    (hF : hol U F) (hG : hol U G) :
    sameOn W (pull Z V (F * G)) (pull Z V F * pull Z V G) := by
  intro z hz
  have hU' := hU.mem_nhds (hZ hz)
  exact pull_mul_at (hV z hz) (fun j ↦ (hF j).analyticAt hU') (fun j ↦ (hG j).analyticAt hU')

private theorem analytic_iteratedDeriv {f : ℂ → ℂ} {x : ℂ} (h : AnalyticAt ℂ f x) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) x := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv

private theorem analytic_coeff_pow {F : Series} {x : ℂ}
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) x) (n : ℕ) (j : ℕ) :
    AnalyticAt ℂ (coeff j (F ^ n)) x := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> exact analyticAt_const
  | succ n ih =>
    rw [pow_succ]
    exact analytic_coeff_mul ih hF j

/-- Local analyticity of the coefficient functions is preserved by Taylor pullback. -/
theorem analytic_coeff_pull {Z V F : Series} {x : ℂ}
    (hZ : ∀ j, AnalyticAt ℂ (coeff j Z) x) (hV : ∀ j, AnalyticAt ℂ (coeff j V) x)
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) (coeff 0 Z x)) (m : ℕ) :
    AnalyticAt ℂ (coeff m (pull Z V F)) x := by
  have hP (j : ℕ) : AnalyticAt ℂ (coeff j (Z - C (coeff 0 Z))) x := by
    rw [map_sub, coeff_C]
    split_ifs with hj
    · exact (hZ j).sub (hZ 0)
    · exact (hZ j).sub analyticAt_const
  rw [pull, coeff_mk]
  refine Finset.analyticAt_fun_sum _ fun j _ ↦ Finset.analyticAt_fun_sum _ fun k _ ↦ ?_
  exact (((analytic_iteratedDeriv (hF j) k).comp (hZ 0)).div
      analyticAt_const (by positivity)).mul
    (analytic_coeff_mul (analytic_coeff_pow hP k) (analytic_coeff_pow hV j) m)

/-- Local equality of the coefficient functions through degree `m` suffices to compute
the pulled coefficient in degree `m`. -/
theorem coeff_pull_congr {Z V F G : Series} {z : ℂ} {m : ℕ}
    (h : ∀ j ≤ m, coeff j F =ᶠ[𝓝 (coeff 0 Z z)] coeff j G) :
    coeff m (pull Z V F) z = coeff m (pull Z V G) z := by
  simp only [pull, coeff_mk]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).iteratedDeriv_eq]

theorem coeff_zero_pull (Z V F : Series) (z : ℂ) :
    coeff 0 (pull Z V F) z = coeff 0 F (coeff 0 Z z) := by
  simp [pull]

theorem pull_add_at {Z V F G : Series} {z : ℂ}
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) (coeff 0 Z z))
    (hG : ∀ j, AnalyticAt ℂ (coeff j G) (coeff 0 Z z)) :
    sameAt z (pull Z V (F + G)) (pull Z V F + pull Z V G) := by
  intro m
  simp only [pull, coeff_mk, map_add, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_add (hF j).contDiffAt (hG j).contDiffAt, add_div, add_mul]

private theorem coeff_pull_of_C (Z V : Series) (f : ℂ → ℂ) (z : ℂ) (m : ℕ) :
    coeff m (pull Z V (C f)) z =
      ∑ k ∈ Finset.range (m + 1), taylorCoeff (coeff 0 Z z) f k *
        coeff m ((Z - C (coeff 0 Z)) ^ k) z := by
  simp only [pull, coeff_mk]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ m))]
  · simp [taylorCoeff]
  · intro j _ hj
    rw [coeff_C, ite_eq_right hj]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [show (0 : ℂ → ℂ) = (fun _ ↦ 0) from rfl]

theorem pull_scalar (Z V : Series) (a : ℂ) :
    pull Z V (C (fun _ ↦ a)) = C (fun _ ↦ a) := by
  ext m z
  rw [coeff_pull_of_C, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ m))]
  · by_cases hm : m = 0 <;> simp [taylorCoeff, hm, coeff_one, coeff_C]
  · intro k _ hk
    simp [taylorCoeff, iteratedDeriv_const, hk]

theorem pull_base_eq (Z V : Series) : pull Z V base = Z := by
  ext m z
  rw [base, coeff_pull_of_C]
  cases m with
  | zero => simp [taylorCoeff]
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_eq_single_of_mem 0
      (Finset.mem_range.mpr (Nat.zero_lt_succ m))]
    · simp [taylorCoeff, coeff_one]
    · intro k _ hk
      rw [taylorCoeff, iteratedDeriv_id]
      simp [hk]

theorem pull_X_at {Z V : Series} {z : ℂ} (hV : coeff 0 V z = 0) :
    sameAt z (pull Z V X) V := by
  intro m
  cases m with
  | zero => rw [coeff_zero_pull, hV, coeff_zero_X]; rfl
  | succ m =>
    simp only [pull, coeff_mk]
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
    · rw [coeff_one_X]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
      · simp
      · intro k _ hk
        simp [show (1 : ℂ → ℂ) = (fun _ ↦ 1) from rfl, iteratedDeriv_const, hk]
    · intro j _ hj
      rw [show coeff j (X : Series) = 0 by simpa [coeff_X_pow, hj] using
        (coeff_X_pow j 1 (R := ℂ → ℂ))]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [show (0 : ℂ → ℂ) = (fun _ ↦ 0) from rfl]

/-- The first nonzero coefficient transforms by the corresponding power of the
linear transverse multiplier. The lower coefficients need only vanish locally. -/
theorem coeff_pull_of_vanish {Z V F : Series} {z : ℂ} (hV : coeff 0 V z = 0) (m : ℕ)
    (hF : ∀ j < m, coeff j F =ᶠ[𝓝 (coeff 0 Z z)] 0) :
    coeff m (pull Z V F) z = coeff m F (coeff 0 Z z) * (coeff 1 V z) ^ m := by
  have h0 : constantCoeff (evaluateSeries z V) = 0 := by
    rwa [← coeff_zero_eq_constantCoeff, coeff_evaluateSeries]
  obtain ⟨R, hR⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hcoeff : coeff m (V ^ m) z = (coeff 1 V z) ^ m := by
    rw [← coeff_evaluateSeries, ← coeff_evaluateSeries, map_pow, hR, mul_pow,
      coeff_X_pow_mul', show coeff 1 (X * R) = coeff 0 R by simp]
    simp
  simp only [pull, coeff_mk]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self m))]
  · simp [hcoeff]
  · intro j hj hjm
    have hjm' : j < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [(hF j hjm').iteratedDeriv_eq, show (0 : ℂ → ℂ) = (fun _ ↦ 0) from rfl,
      iteratedDeriv_const]
    simp

theorem coeff_pull_C (B : ℂ → ℂ) (V F : Series) (z : ℂ) (m : ℕ) :
    coeff m (pull (C B) V F) z =
      ∑ j ∈ Finset.range (m + 1), coeff j F (B z) * coeff m (V ^ j) z := by
  simp only [pull, coeff_zero_C, coeff_mk, sub_self]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : 0 ∈ Finset.range (m + 1 - j) := by
    rw [Finset.mem_range] at hj ⊢
    omega
  rw [Finset.sum_eq_single_of_mem 0 hj']
  · simp
  · intro k _ hk
    simp [zero_pow hk]

private theorem evaluateSeries_pull_C (B : ℂ → ℂ) {W : Series} (F : Series) {z : ℂ}
    (hW : coeff 0 W z = 0) :
    evaluateSeries z (pull (C B) W F) = (evaluateSeries (B z) F).subst (evaluateSeries z W) := by
  have h0 : coeff 0 (evaluateSeries z W) = 0 := by rwa [coeff_evaluateSeries]
  have h := PowerSeries.HasSubst.of_constantCoeff_zero'
    (by simpa only [coeff_zero_eq_constantCoeff] using h0)
  apply PowerSeries.ext
  intro m
  rw [coeff_evaluateSeries, coeff_pull_C, PowerSeries.coeff_subst' h]
  simp only [smul_eq_mul, ← map_pow, coeff_evaluateSeries]
  symm
  apply finsum_eq_sum_of_support_subset
  intro j hj
  by_contra hj'
  change j ∉ Finset.range (m + 1) at hj'
  have hm : m < j := by simpa using hj'
  have hzero := order_pow_of_coeff_zero h0 j m hm
  rw [map_zero, ← map_pow, coeff_evaluateSeries] at hzero
  rw [Function.mem_support, hzero, mul_zero] at hj
  exact hj rfl

/-- Compose a general Taylor pullback with a second pullback that has no positive-order
base increment. The intermediate series can have arbitrary coefficient functions. -/
theorem pull_comp_C_at {B : ℂ → ℂ} {Z V W F : Series} {z : ℂ}
    (hW : coeff 0 W z = 0) (hV : coeff 0 V (B z) = 0)
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) (coeff 0 Z (B z))) :
    sameAt z (pull (C B) W (pull Z V F)) (pull (pull (C B) W Z) (pull (C B) W V) F) := by
  have hVW : coeff 0 (pull (C B) W V) z = 0 := by
    rwa [coeff_zero_pull, coeff_zero_C]
  have hZ : coeff 0 (pull (C B) W Z) z = coeff 0 Z (B z) := by
    rw [coeff_zero_pull, coeff_zero_C]
  have hF' : ∀ j, AnalyticAt ℂ (coeff j F) (coeff 0 (pull (C B) W Z) z) := hZ ▸ hF
  have hP : coeff 0 (evaluateSeries (B z) (Z - C (coeff 0 Z))) = 0 := by
    rw [coeff_evaluateSeries, map_sub, coeff_zero_C]
    exact sub_self _
  have hV' : coeff 0 (evaluateSeries (B z) V) = 0 := by rwa [coeff_evaluateSeries]
  have hW' : constantCoeff (evaluateSeries z W) = 0 := by
    rwa [← coeff_zero_eq_constantCoeff, coeff_evaluateSeries]
  have hS := PowerSeries.HasSubst.of_constantCoeff_zero' hW'
  have hEq : evaluateSeries z (pull (C B) W (pull Z V F)) =
      evaluateSeries z (pull (pull (C B) W Z) (pull (C B) W V) F) := by
    rw [evaluateSeries_pull_C B _ hW, evaluateSeries_pull hV hF, evaluateSeries_pull hVW hF']
    rw [PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (hasSubst_substitution hP hV') hS.const]
    have hTaylor : taylorSeries (coeff 0 Z (B z)) F hF =
        taylorSeries (coeff 0 (pull (C B) W Z) z) F hF' := by
      generalize hF' = h
      revert h
      rw [hZ]
      intro
      rfl
    rw [hTaylor]
    congr 1
    funext i
    cases i with
    | none => exact (evaluateSeries_pull_C B V hW).symm
    | some u =>
      change (evaluateSeries (B z) (Z - C (coeff 0 Z))).subst (evaluateSeries z W) =
        evaluateSeries z (pull (C B) W Z - C (coeff 0 (pull (C B) W Z)))
      rw [map_sub, map_sub, PowerSeries.subst_sub hS, evaluateSeries_pull_C B Z hW]
      simp only [evaluateSeries_C, PowerSeries.subst_C, hZ]
      rfl
  intro m
  simpa only [coeff_evaluateSeries] using congrArg (coeff m) hEq

/-- Postcompose a Taylor pullback with a fixed-base transverse substitution. -/
theorem pull_comp_vertical_at {Z V W F : Series} {z : ℂ}
    (hW : coeff 0 W z = 0) (hV : coeff 0 V z = 0)
    (hF : ∀ j, AnalyticAt ℂ (coeff j F) (coeff 0 Z z)) :
    sameAt z (pull base W (pull Z V F)) (pull (pull base W Z) (pull base W V) F) :=
  pull_comp_C_at (B := id) hW hV hF

example :
    coeff 1 (pull (C (fun z : ℂ ↦ z + 1)) (X * C id) (X * base)) (2 : ℂ) = 6 := by
  rw [coeff_pull_C]
  norm_num [Finset.sum_range_succ, base, coeff_zero_X, coeff_one_X]

end FormalNeighborhoods.Series
