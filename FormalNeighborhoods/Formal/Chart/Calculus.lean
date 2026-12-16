module

public import FormalNeighborhoods.Formal.Chart.Defs
public import FormalNeighborhoods.Formal.LogForm
public import FormalNeighborhoods.Polar.Entire

/-!
# Calculus of formal neighbourhood charts

Analytic coefficients permit formal substitution and a chain rule for the Jacobian. These identities describe the action and composition of charts on the base and normal coordinates.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

theorem Entire.X : Entire (X : Series) := by
  intro j z
  rw [coeff_X]
  split_ifs <;> exact analyticAt_const

theorem Entire.base : Entire Series.base := by
  intro j z
  rw [Series.base, coeff_C]
  split_ifs
  · exact analyticAt_id
  · exact analyticAt_const

theorem Entire.pull {Z V F : Series} (eZ : Entire Z) (eV : Entire V) (eF : Entire F) :
    Entire (Series.pull Z V F) := fun j z ↦ Series.analytic_coeff_pull
      (fun i ↦ eZ i z) (fun i ↦ eV i z) (fun i ↦ eF i (coeff 0 Z z)) j

theorem Series.pull_mul_entire {Z V F G : Series} (hV : coeff 0 V = 0)
    (eF : Entire F) (eG : Entire G) : pull Z V (F * G) = pull Z V F * pull Z V G := by
  ext j z
  exact pull_mul_at (congrFun hV z) (fun i ↦ eF i _) (fun i ↦ eG i _) j

theorem Series.pull_sub_entire {Z V F G : Series} (eF : Entire F) (eG : Entire G) :
    pull Z V (F - G) = pull Z V F - pull Z V G := by
  ext m z
  simp only [pull, coeff_mk, map_sub, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_sub (eF j _).contDiffAt (eG j _).contDiffAt, sub_div, sub_mul]

theorem Series.pull_agree_coordinates {Z Z' V V' : Series} {m : ℕ}
    (hZ : AgreeBelow m Z Z') (hV : AgreeBelow m V V') (F : Series) :
    AgreeBelow m (pull Z V F) (pull Z' V' F) := by
  intro j hj
  funext z
  simp only [pull, coeff_mk, hZ 0 (Nat.zero_lt_of_lt hj)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [((hZ.sub (AgreeBelow.refl m (C (coeff 0 Z')))).pow k |>.mul (hV.pow i)) j hj]

theorem Series.pull_comp_entire {Z V Z' V' F : Series} (eZ : Entire Z) (eV : Entire V)
    (eF : Entire F) (hV : coeff 0 V = 0) (hV' : coeff 0 V' = 0) :
    pull Z' V' (pull Z V F) = pull (pull Z' V' Z) (pull Z' V' V) F := by
  ext j z
  exact pull_comp_at (fun i ↦ eZ i _) (fun i ↦ eV i _) (hV ▸ Filter.EventuallyEq.rfl)
    (congrFun hV' z) (fun i ↦ eF i _) j

theorem Series.pull_chain_entire (a : Axis) {Z V F : Series} (eZ : Entire Z) (eV : Entire V)
    (eF : Entire F) (hV : coeff 0 V = 0) :
    a.diff (pull Z V F) = pull Z V (dz F) * a.diff Z + pull Z V (derivative F) * a.diff V := by
  ext j z
  apply (evaluate_eq_iff.mp ?_) j
  rw [map_add, map_mul, map_mul]
  exact pull_chain a (fun i ↦ eZ i z) (fun i ↦ eV i z) (hV ▸ Filter.EventuallyEq.rfl)
    (fun i ↦ eF i (coeff 0 Z z))

theorem Series.jacobian_comp {Z V Z' V' : Series} (eZ : Entire Z) (eV : Entire V)
    (eZ' : Entire Z') (eV' : Entire V') (hV' : coeff 0 V' = 0) :
    jacobian (pull Z' V' Z) (pull Z' V' V) = pull Z' V' (jacobian Z V) * jacobian Z' V' := by
  have hD (F : Series) (eF : Entire F) : Entire (dz F) := by
    intro j z
    rw [coeff_dz]
    exact (eF j z).deriv
  have hVd (F : Series) (eF : Entire F) : Entire (derivative F) := by
    intro j z
    rw [coeff_derivative]
    change AnalyticAt ℂ (fun w ↦ coeff (j + 1) F w * ((j : ℂ) + 1)) z
    exact (eF (j + 1) z).mul analyticAt_const
  have hc (F : Series) (eF : Entire F) := pull_chain_entire Axis.horizontal eZ' eV' eF hV'
  have hd (F : Series) (eF : Entire F) := pull_chain_entire Axis.vertical eZ' eV' eF hV'
  simp only [Axis.diff] at hc hd
  rw [jacobian, jacobian, jacobian, hc Z eZ, hc V eV, hd Z eZ, hd V eV,
    pull_sub_entire ((hVd V eV).mul (hD Z eZ)) ((hD V eV).mul (hVd Z eZ)),
    pull_mul_entire hV' (hVd V eV) (hD Z eZ), pull_mul_entire hV' (hD V eV) (hVd Z eZ)]
  ring

theorem ChartMap.logJac_eq_jacobian (A : ChartMap) : A.logJac = Series.jacobian A.Z (X * A.R) := by
  have hd : dz ((X : Series) * A.R) = X * dz A.R := by
    ext j z
    cases j with
    | zero => simp [coeff_dz, coeff_zero_X_mul]
    | succ j => simp [coeff_dz, coeff_succ_X_mul]
  rw [ChartMap.logJac, Series.jacobian, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, hd, euler, euler]
  ring

theorem ChartMap.act_transverse (A : ChartMap) : A.act X = X * A.R := by
  ext m z
  exact Series.pull_X_at (by simp [coeff_zero_X_mul]) m

theorem ChartMap.act_base (A : ChartMap) : A.act Series.base = A.Z :=
  Series.pull_base_eq _ _

theorem ChartMap.act_entire {A : ChartMap} (eZ : Entire A.Z) (eR : Entire A.R)
    {F : Series} (eF : Entire F) : Entire (A.act F) := eZ.pull (Entire.X.mul eR) eF

theorem ChartMap.act_agree_chart {A B : ChartMap} {m : ℕ}
    (hZ : AgreeBelow m A.Z B.Z) (hR : AgreeBelow m A.R B.R) (F : Series) :
    AgreeBelow m (A.act F) (B.act F) :=
  Series.pull_agree_coordinates hZ ((AgreeBelow.refl m X).mul hR) F

theorem ChartMap.act_sub {A : ChartMap} {F G : Series} (eF : Entire F) (eG : Entire G) :
    A.act (F - G) = A.act F - A.act G := Series.pull_sub_entire eF eG

theorem ChartMap.act_one (A : ChartMap) : A.act 1 = 1 := Series.pull_one _ _

theorem ChartMap.act_add {A : ChartMap} {F G : Series} (eF : Entire F) (eG : Entire G) :
    A.act (F + G) = A.act F + A.act G := by
  ext j z
  exact Series.pull_add_at (fun i ↦ eF i _) (fun i ↦ eG i _) j

theorem ChartMap.act_mul {A : ChartMap} {F G : Series} (eF : Entire F) (eG : Entire G) :
    A.act (F * G) = A.act F * A.act G := Series.pull_mul_entire (coeff_zero_X_mul _) eF eG

/-- Composition by formal substitution of the base coordinate and transverse multiplier. -/
def ChartMap.compose (A B : ChartMap) : ChartMap := ⟨A.act B.Z, A.R * A.act B.R⟩

theorem ChartMap.compose_act {A B : ChartMap} (eZ : Entire B.Z) (eR : Entire B.R)
    {F : Series} (eF : Entire F) : (A.compose B).act F = A.act (B.act F) := by
  have hv := A.act_mul Entire.X eR
  rw [A.act_transverse, mul_assoc] at hv
  rw [ChartMap.act, ChartMap.compose, ← hv]
  exact (Series.pull_comp_entire eZ (Entire.X.mul eR) eF (coeff_zero_X_mul _) (coeff_zero_X_mul _)).symm

theorem ChartMap.compose_logJac {A B : ChartMap} (eZA : Entire A.Z) (eRA : Entire A.R)
    (eZB : Entire B.Z) (eRB : Entire B.R) :
    (A.compose B).logJac = A.act B.logJac * A.logJac := by
  have hv := A.act_mul Entire.X eRB
  rw [A.act_transverse, mul_assoc] at hv
  rw [A.logJac_eq_jacobian, B.logJac_eq_jacobian, (A.compose B).logJac_eq_jacobian,
    ChartMap.compose, ← hv]
  exact Series.jacobian_comp eZB (Entire.X.mul eRB) eZA (Entire.X.mul eRA) (coeff_zero_X_mul _)

end FormalNeighborhoods
