module

public import FormalNeighborhoods.Harmonic.Projection.Wall.Residue

/-!
# Relative Hamiltonians for operator variations

A filtered Poisson derivation relative to an algebra map can be represented by a Hamiltonian
under the order and periodicity hypotheses. This identifies the infinitesimal operator by
comparing its effect on the coordinate functions.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Series
open scoped Topology

private theorem bracket_base_coeff (F : Series) (n : ℕ) :
    coeff n (bracket F base) = fun z ↦ kappa⁻¹ * (n : ℂ) * coeff n F z := by
  have hd : dz base = 1 := by
    ext j z
    rw [base, coeff_dz, coeff_C, coeff_one]
    cases j
    · simp
    · simp
  have he : euler base = 0 := by
    ext j z
    rw [base, coeff_euler, coeff_C, map_zero]
    cases j <;> simp
  rw [bracket, hd, he, mul_one, mul_zero, sub_zero, coeff_C_mul, coeff_euler]
  funext z
  simp [mul_assoc]

private def entireMonomial (n : ℕ) (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) : entireSeries :=
  ⟨monomial n f, fun j z ↦ by
    rw [coeff_monomial]
    split
    · exact hf z
    · exact analyticAt_const⟩

private theorem entireMonomial_order (n : ℕ) (f : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) : JetEq n (entireMonomial n f hf).val 0 := by
  intro j hj
  change coeff j (monomial n f) = coeff j (0 : Series)
  rw [coeff_monomial, ite_eq_right (show j ≠ n by omega), map_zero]

private theorem periodic_plus {F G : Series} (hF : PeriodicSeries F) (hG : PeriodicSeries G) :
    PeriodicSeries (F + G) := by
  intro n z
  simp only [map_add, Pi.add_apply, hF n z, hG n z]

private theorem periodic_times {F G : Series} (hF : PeriodicSeries F) (hG : PeriodicSeries G) :
    PeriodicSeries (F * G) := by
  intro n z
  simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply, hF _ z, hG _ z]

private theorem periodic_minus {F G : Series} (hF : PeriodicSeries F) (hG : PeriodicSeries G) :
    PeriodicSeries (F - G) := by
  intro n z
  simp only [map_sub, Pi.sub_apply, hF n z, hG n z]

private theorem periodic_scalar (c : ℂ) : PeriodicSeries (C (fun _ ↦ c)) := by
  intro n z
  rw [coeff_C]
  split <;> rfl

private theorem periodic_euler {F : Series} (hF : PeriodicSeries F) : PeriodicSeries (euler F) := by
  intro n z
  simp only [coeff_euler, Pi.mul_apply, Pi.natCast_apply, hF n z]

private theorem periodic_poisson {F G : Series} (hF : PeriodicSeries F) (hG : PeriodicSeries G) :
    PeriodicSeries (bracket F G) :=
  periodic_times (periodic_scalar _) <| periodic_minus (periodic_times (periodic_euler hF) hG.dz)
    (periodic_times hF.dz (periodic_euler hG))

private theorem solve_hamiltonian_on_base (Z R : entireSeries)
    (hZ : JetEq 1 Z.val base) (hR : JetEq 1 R.val 0) :
    ∃ K : entireSeries, JetEq 1 K.val 0 ∧ poissonBracket K Z = R ∧
      (PeriodicSeries (Z.val - base) → PeriodicSeries R.val → PeriodicSeries K.val) := by
  let correction (n : ℕ) (H : entireSeries) : ℂ → ℂ := fun z ↦ kappa / (n : ℂ) *
    (coeff n R.val z - coeff n (poissonBracket H Z).val z)
  have hcA (n : ℕ) (H : entireSeries) (z : ℂ) : AnalyticAt ℂ (correction n H) z :=
    analyticAt_const.mul ((R.property n z).sub ((poissonBracket H Z).property n z))
  let inc (n : ℕ) (H : entireSeries) : entireSeries :=
    entireMonomial (n + 1) (correction (n + 1) H) (hcA (n + 1) H)
  let approx : ℕ → entireSeries := Nat.rec 0 fun n H ↦ H + inc n H
  have hinc (n : ℕ) : JetEq (n + 1) (inc n (approx n)).val 0 :=
    entireMonomial_order _ _ _
  have hagree (n : ℕ) : JetEq (n + 1) (approx (n + 1)).val (approx n).val := by
    change JetEq (n + 1) ((approx n).val + (inc n (approx n)).val) (approx n).val
    simpa only [add_zero] using (JetEq.refl (approx n).val).add (hinc n)
  have hz : JetEq 1 (Z.val - base) 0 := by
    intro j hj
    rw [map_sub, hZ j hj, sub_self, map_zero]
  have hLead (n : ℕ) (H : entireSeries) :
      coeff (n + 1) (poissonBracket (inc n H) Z).val =
        coeff (n + 1) R.val - coeff (n + 1) (poissonBracket H Z).val := by
    let B := inc n H
    have hsplit : bracket B.val Z.val = bracket B.val base + bracket B.val (Z.val - base) := by
      have hh := map_add (poissonBracket B) entireBase (Z - entireBase)
      rw [add_sub_cancel] at hh
      simpa only [poissonBracket_apply, Subalgebra.coe_add, Subalgebra.coe_sub,
        show entireBase.val = base from rfl]
        using congrArg Subtype.val hh
    have hzero := bracket_order (entireMonomial_order (n + 1) (correction (n + 1) H)
      (hcA (n + 1) H)) hz (n + 1)
      (Nat.lt_succ_self (n + 1))
    rw [poissonBracket_apply, hsplit, map_add, hzero, map_zero, add_zero, bracket_base_coeff]
    change (fun z ↦ kappa⁻¹ * ((n + 1 : ℕ) : ℂ) *
      coeff (n + 1) (monomial (n + 1) (correction (n + 1) H)) z) = _
    rw [coeff_monomial, ite_eq_left rfl]
    funext z
    simp only [correction, Pi.sub_apply]
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp [hn, kappa_ne_zero]
  have hApp (n : ℕ) : JetEq (n + 1) (poissonBracket (approx n) Z).val R.val := by
    induction n with
    | zero =>
        change JetEq 1 (poissonBracket 0 Z).val R.val
        rw [map_zero, LinearMap.zero_apply, Subalgebra.coe_zero]
        exact hR.symm
    | succ n ih =>
        intro j hj
        have hStep : coeff j (poissonBracket (approx (n + 1)) Z).val =
            coeff j (poissonBracket (approx n) Z).val +
              coeff j (poissonBracket (inc n (approx n)) Z).val := by
          change coeff j (poissonBracket (approx n + inc n (approx n)) Z).val = _
          rw [map_add, LinearMap.add_apply, Subalgebra.coe_add, map_add]
        rw [hStep]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
        · have hv := bracket_order (hinc n) (eqBelow_zero Z.val 0) j (by simpa using hj')
          rw [← poissonBracket_apply (inc n (approx n)) Z] at hv
          rw [hv, map_zero, add_zero, ih j hj']
        · rw [hLead, add_sub_cancel]
  let L : Series := assembleJets (fun n ↦ (approx n).val)
  have hL (n : ℕ) : JetEq n L (approx n).val :=
    assemble_spec _ (fun n ↦ (hagree n).mono (Nat.le_succ n)) n
  let K : entireSeries := ⟨L, fun j z ↦ by
    rw [hL (j + 1) j (Nat.lt_succ_self j)]
    exact (approx (j + 1)).property j z⟩
  have hK₀ : JetEq 1 K.val 0 :=
    (hL 1).trans (hagree 0)
  have hKeq : poissonBracket K Z = R := by
    apply Subtype.ext
    apply PowerSeries.ext
    intro j
    rw [poissonBracket_apply, (JetEq.bracket (hL (j + 1)) (JetEq.refl _)) j
      (Nat.lt_succ_self _)]
    rw [← poissonBracket_apply (approx (j + 1)) Z]
    exact hApp (j + 1) j (by omega)
  refine ⟨K, hK₀, hKeq, fun hZp hRp ↦ ?_⟩
  have hApp_p (n : ℕ) : PeriodicSeries (approx n).val := by
    induction n with
    | zero => intro j z; simp [approx]
    | succ n ih =>
        change PeriodicSeries ((approx n).val + (inc n (approx n)).val)
        refine periodic_plus ih fun j z ↦ ?_
        change coeff j (monomial (n + 1) (correction (n + 1) (approx n))) (z + 1) =
          coeff j (monomial (n + 1) (correction (n + 1) (approx n))) z
        rw [coeff_monomial]
        split
        · have he : PeriodicSeries (bracket (approx n).val base) := by
            intro k s
            rw [bracket_base_coeff]
            exact congrArg (fun x : ℂ ↦ kappa⁻¹ * (k : ℂ) * x) (ih k s)
          have hsplit : PeriodicSeries (bracket (approx n).val Z.val) := by
            have hh := map_add (poissonBracket (approx n)) entireBase (Z - entireBase)
            rw [add_comm entireBase, sub_add_cancel] at hh
            have hh' := congrArg Subtype.val hh
            simp only [poissonBracket_apply, Subalgebra.coe_add, Subalgebra.coe_sub] at hh'
            rw [hh']
            exact periodic_plus he (periodic_poisson ih hZp)
          simp only [correction, hRp _ z, poissonBracket_apply, hsplit _ z]
        · rfl
  intro j z
  change coeff j L (z + 1) = coeff j L z
  rw [hL (j + 1) j (Nat.lt_succ_self j)]
  exact hApp_p (j + 1) j z

private theorem poissonBracket_monomial_base (n : ℕ) (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) :
    poissonBracket (entireMonomial n f hf) entireBase =
      (kappa⁻¹ * (n : ℂ)) • entireMonomial n f hf := by
  apply Subtype.ext
  ext j z
  rw [poissonBracket_apply, Subalgebra.coe_smul]
  change coeff j (bracket (monomial n f) base) z =
    coeff j ((kappa⁻¹ * (n : ℂ)) • monomial n f) z
  rw [bracket_base_coeff, coeff_smul, coeff_monomial]
  by_cases hj : j = n
  · subst j
    rfl
  · simp [hj]

/-- A degree-raising map that intertwines the base adjoint vanishes. -/
private theorem linearMap_zero_of_base (Z : entireSeries) (E : entireSeries →ₗ[ℂ] entireSeries)
    (hZ : JetEq 1 Z.val base)
    (hE : ∀ m F, JetEq m F.val 0 → JetEq (m + 1) (E F).val 0)
    (hbase : ∀ F, E (poissonBracket F entireBase) = poissonBracket (E F) Z) :
    ∀ F, E F = 0 := by
  have hz : JetEq 1 (Z.val - base) 0 := by
    intro j hj
    rw [map_sub, hZ j hj, sub_self, map_zero]
  have hMono (n : ℕ) (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) :
      E (entireMonomial n f hf) = 0 := by
    let M := entireMonomial n f hf
    have hM := entireMonomial_order n f hf
    have he := hbase M
    rw [show poissonBracket M entireBase = (kappa⁻¹ * (n : ℂ)) • M from
      poissonBracket_monomial_base n f hf, map_smul] at he
    have hsplit : bracket (E M).val Z.val =
        bracket (E M).val base + bracket (E M).val (Z.val - base) := by
      have hh := map_add (poissonBracket (E M)) entireBase (Z - entireBase)
      rw [add_sub_cancel] at hh
      simpa only [poissonBracket_apply, Subalgebra.coe_add, Subalgebra.coe_sub,
        show entireBase.val = base from rfl]
        using congrArg Subtype.val hh
    apply Subtype.ext
    apply PowerSeries.ext
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
        by_cases hj : j ≤ n
        · exact hE n M hM j (Nat.lt_succ_iff.mpr hj)
        have hvan : JetEq j (E M).val 0 := ih
        have hv := bracket_order hvan hz j (Nat.lt_succ_self _)
        funext z
        have hh := congrArg (fun T : entireSeries ↦ coeff j T.val z) he
        rw [Subalgebra.coe_smul, coeff_smul, Pi.smul_apply, smul_eq_mul, poissonBracket_apply,
          hsplit, map_add, Pi.add_apply, hv, map_zero, Pi.zero_apply, add_zero,
          bracket_base_coeff] at hh
        have hf : (kappa⁻¹ * (n : ℂ) - kappa⁻¹ * (j : ℂ)) * coeff j (E M).val z = 0 := by
          linear_combination hh
        have hn : (n : ℂ) ≠ j := by exact_mod_cast (show n ≠ j by omega)
        rw [← mul_sub] at hf
        exact (mul_eq_zero.mp hf).resolve_left
          (mul_ne_zero (inv_ne_zero kappa_ne_zero) (sub_ne_zero.mpr hn))
  intro F
  apply Subtype.ext
  apply PowerSeries.ext
  intro n
  change coeff n (E F).val = coeff n (0 : Series)
  let approx : entireSeries := ∑ j ∈ Finset.range n, entireMonomial j (coeff j F.val) (F.property j)
  have hsum : approx.val = ∑ j ∈ Finset.range n, monomial j (coeff j F.val) := by
    change (Subalgebra.val entireSeries) (∑ j ∈ Finset.range n,
      entireMonomial j (coeff j F.val) (F.property j)) = _
    rw [map_sum]
    rfl
  have happrox : JetEq n (F - approx).val 0 := by
    intro j hj
    have hj' : j ∈ Finset.range n := Finset.mem_range.mpr hj
    simp only [Subalgebra.coe_sub, map_sub, map_zero, sub_eq_zero, hsum, map_sum]
    rw [Finset.sum_eq_single_of_mem j hj']
    · exact (coeff_monomial_same j (coeff j F.val)).symm
    · intro k _ hkj
      change coeff j (monomial k (coeff k F.val)) = 0
      rw [coeff_monomial, ite_eq_right hkj.symm]
  have hz' : E approx = 0 := by
    simp only [approx, map_sum, hMono, Finset.sum_const_zero]
  have hcoeff := hE n (F - approx) happrox n (Nat.lt_succ_self _)
  simpa only [map_sub, hz', sub_zero] using hcoeff

/-- A degree-raising relative Poisson derivation is Hamiltonian. For an integer-periodic
derivation and a base image whose increment is periodic, the Hamiltonian is periodic. -/
theorem exists_relativeHamiltonian (V : entireSeries →ₐ[ℂ] entireSeries)
    (D : entireSeries →ₗ[ℂ] entireSeries)
    (hV : ∀ m F, JetEq m F.val 0 → JetEq (m + 1) (V F).val F.val)
    (hVp : ∀ F G, V (poissonBracket F G) = poissonBracket (V F) (V G))
    (hD : ∀ m F, JetEq m F.val 0 → JetEq (m + 1) (D F).val 0)
    (hDp : ∀ F G, D (poissonBracket F G) =
      poissonBracket (D F) (V G) + poissonBracket (V F) (D G)) :
    ∃ K : entireSeries, JetEq 1 K.val 0 ∧ (∀ F, D F = poissonBracket K (V F)) ∧
      (PeriodicSeries ((V entireBase).val - base) →
        PeriodicSeries (D entireBase).val → PeriodicSeries K.val) := by
  have hZ := hV 0 entireBase (eqBelow_zero _ _)
  have hR := hD 0 entireBase (eqBelow_zero _ _)
  obtain ⟨K, hK, hKeq, hp⟩ := solve_hamiltonian_on_base (V entireBase) (D entireBase) hZ hR
  let E := D - (poissonBracket K).comp V.toLinearMap
  have ebase : E entireBase = 0 := by
    change D entireBase - poissonBracket K (V entireBase) = 0
    rw [hKeq, sub_self]
  have hE (m : ℕ) (F : entireSeries) (hF : JetEq m F.val 0) : JetEq (m + 1) (E F).val 0 := by
    have hVF := ((hV m F hF).mono (Nat.le_succ m)).trans hF
    have hh := bracket_order hK hVF
    intro j hj
    change coeff j ((D F).val - (poissonBracket K (V F)).val) = coeff j (0 : Series)
    rw [map_sub, hD m F hF j hj, poissonBracket_apply, hh j (by omega), sub_self]
    simp
  have hEp (F G : entireSeries) :
      E (poissonBracket F G) = poissonBracket (E F) (V G) + poissonBracket (V F) (E G) := by
    have hh := hamiltonian_jacobi K (V F) (V G)
    simp only [← poissonBracket_eq_hamiltonian] at hh
    change D (poissonBracket F G) - poissonBracket K (V (poissonBracket F G)) =
      poissonBracket (D F - poissonBracket K (V F)) (V G) +
        poissonBracket (V F) (D G - poissonBracket K (V G))
    rw [hDp, hVp, hh, map_sub, LinearMap.sub_apply, map_sub]
    abel
  have eF := linearMap_zero_of_base (V entireBase) E hZ hE (fun F ↦ by
    rw [hEp, ebase, map_zero, add_zero])
  refine ⟨K, hK, fun F ↦ ?_, hp⟩
  exact sub_eq_zero.mp (eF F)

end FormalNeighborhoods
