module

public import FormalNeighborhoods.Harmonic.Projection.Wall.Variation
public import FormalNeighborhoods.Harmonic.Projection.Differentiation

/-! Differentiation of the finite ordered product of wall flows. -/
@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Series Finset

variable {d : Data}

private def wallElement (h : Walls d) (s : ℚ) : entireSeries :=
  ⟨wall h s, entire_wall h s⟩

private theorem wall_add_smul (h ξ : Walls d) (s : ℚ) (t : ℂ) :
    wall (h+t • ξ) s = wall h s + t • wall ξ s := by
  ext j z
  have ht : coeff j (t • wall ξ s) z = t * coeff j (wall ξ s) z := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply, coeff_C_mul]
    rfl
  rw [map_add, Pi.add_apply, ht]
  simp only [wall, coeff_mk, Walls.entry]
  split_ifs <;> simp [smul_eq_mul]
  ring
private theorem bracket_smul_right (H F : entireSeries) (t : ℂ) :
    bracket H.val ((t • F).val) = t • bracket H.val F.val := by
  have he := congrArg Subtype.val ((hamiltonianDerivation H).toLinearMap.map_smul t F)
  simpa only [Derivation.coeFn_coe, hamiltonianDerivation_apply, Subalgebra.coe_smul] using he

private theorem bracket_smul_left (H F : entireSeries) (t : ℂ) :
    bracket ((t • H).val) F.val = t • bracket H.val F.val := by
  rw [bracket_antisymm ((t • H).val), bracket_smul_right F H t, ← smul_neg,
    ← bracket_antisymm]

private theorem iterate_smul_bracket (H F : entireSeries) (t : ℂ) (j : ℕ) :
    (bracket (t • H).val)^[j] F.val = (t^j) • (bracket H.val)^[j] F.val := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      ← hamiltonian_iterate_coe, ← Subalgebra.coe_smul, bracket_smul_left,
      bracket_smul_right, hamiltonian_iterate_coe, smul_smul, pow_succ, mul_comm t]

private theorem rayFlow_param (h ξ : Walls d) (s : ℚ) (F : entireSeries) (t : ℂ) :
    rayFlow (h+t • ξ) s F.val = hamiltonFlow (t • wall ξ s) (rayFlow h s F.val) := by
  let H := wallElement h s
  let K := wallElement ξ s
  have hK : JetEq 1 (t • K).val 0 := by
    intro k hk
    have hh := wall_positive ξ s k hk
    rw [Subalgebra.coe_smul, Algebra.smul_def, PowerSeries.algebraMap_apply, coeff_C_mul]
    change _ * coeff k (wall ξ s) = coeff k (0 : Series)
    rw [hh, map_zero, mul_zero]
  have hc : bracket (t • K).val H.val = 0 := by
    rw [bracket_smul_left]
    change t • bracket (wall ξ s) (wall h s) = 0
    rw [bracket_walls_same_slope, smul_zero]
  rw [rayFlow_eq_flow, wall_add_smul, add_comm, rayFlow_eq_flow]
  exact flow_add_of_commute (t • K).property H.property F.property hK (wall_positive h s) hc

private theorem flow_scaled_eqBelow (H F : entireSeries) (hH : JetEq 1 H.val 0)
    (t : ℂ) (n : ℕ) :
    JetEq (n+1) (hamiltonFlow (t • H).val F.val)
      (∑ j ∈ range (n+1), (t^j) • hamiltonDivided H F j) := by
  have ht : JetEq 1 (t • H).val 0 := by
    intro k hk
    rw [Subalgebra.coe_smul, Algebra.smul_def, PowerSeries.algebraMap_apply, coeff_C_mul, hH k hk,
      map_zero, mul_zero]
  refine (flow_eqBelow_sum ht F n).trans ?_
  intro k hk
  simp only [map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold hamiltonDivided
  rw [hamiltonian_iterate_coe, hamiltonian_iterate_coe, iterate_smul_bracket, smul_smul, smul_smul, mul_comm]

namespace VarySeries

variable {F G : ℂ → Series}

theorem const_series (F : Series) : VarySeries (fun _ ↦ F) :=
  fun _ ↦ FiniteVariation.const _

theorem dz_vary (hF : VarySeries F) (eF : ∀ t, Entire (F t)) :
    VarySeries (fun t ↦ dz (F t)) := by
  intro j
  simp only [coeff_dz]
  have h := ((hF j).comp fun p : Unit × ℂ ↦ p.2).deriv_right
    (fun t _ z ↦ (eF t j z).differentiableAt)
  exact h.comp fun z ↦ ((),z)

theorem bracket_vary (hF : VarySeries F) (hG : VarySeries G)
    (eF : ∀ t, Entire (F t)) (eG : ∀ t, Entire (G t)) :
    VarySeries (fun t ↦ FormalNeighborhoods.bracket (F t) (G t)) := by
  intro k
  simp only [FormalNeighborhoods.bracket, coeff_C_mul, Pi.mul_apply, map_sub, Pi.sub_apply]
  simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply]
  apply (FiniteVariation.const _).mul
  apply FiniteVariation.sub
  · apply FiniteVariation.sum
    intro p _
    simp only [coeff_euler, Pi.mul_apply, Pi.natCast_apply]
    exact ((FiniteVariation.const _).mul (hF p.1)).mul (hG.dz_vary eG p.2)
  · apply FiniteVariation.sum
    intro p _
    simp only [coeff_euler, Pi.mul_apply, Pi.natCast_apply]
    exact (hF.dz_vary eF p.1).mul ((FiniteVariation.const _).mul (hG p.2))

private theorem bracket_iterate_vary (hF : VarySeries F) (hG : VarySeries G)
    (eF : ∀ t, Entire (F t)) (eG : ∀ t, Entire (G t)) (j : ℕ) :
    VarySeries (fun t ↦ (FormalNeighborhoods.bracket (F t))^[j] (G t)) :=
  Nat.rec hG (fun j ih ↦ by
    simp only [Function.iterate_succ_apply']
    have hh (t : ℂ) : Entire ((FormalNeighborhoods.bracket (F t))^[j] (G t)) := by
      have hh := entire_iterate_poleBracket 0 j (eF t) (eG t)
      have h0 : poleBracket 0 (F t) = FormalNeighborhoods.bracket (F t) := by
        funext L
        simp [poleBracket, show C (fun _ : ℂ ↦ (0 : ℂ)) = (0 : Series) from map_zero C]
      rwa [h0] at hh
    exact hF.bracket_vary ih eF hh) j

theorem flow_vary (hF : VarySeries F) (hG : VarySeries G)
    (eF : ∀ t, Entire (F t)) (eG : ∀ t, Entire (G t)) :
    VarySeries (fun t ↦ hamiltonFlow (F t) (G t)) := by
  intro k
  simp only [hamiltonFlow, coeff_mk, div_eq_mul_inv]
  exact FiniteVariation.sum _ _ fun j _ ↦
    (bracket_iterate_vary hF hG eF eG j k).mul (FiniteVariation.const _)

end VarySeries

private theorem varying_wall (h ξ : Walls d) (s : ℚ) :
    VarySeries (fun t ↦ wall (h+t • ξ) s) := by
  intro j
  simp_rw [wall_add_smul, map_add, Pi.add_apply]
  apply (FiniteVariation.const _).add
  have he (t : ℂ) : coeff j (t • wall ξ s) = fun z ↦ t * coeff j (wall ξ s) z := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply, coeff_C_mul]
    rfl
  simp_rw [he]
  exact FiniteVariation.atom differentiableAt_id _

private theorem entire_vary_wallProduct (h ξ : Walls d) (ss : List ℚ) (F : entireSeries) :
    VarySeries (fun t ↦ wallProduct (h+t • ξ) ss F.val) := by
  induction ss with
  | nil => exact VarySeries.const_series _
  | cons s ss ih =>
    change VarySeries (fun t ↦ rayFlow (h+t • ξ) s (wallProduct (h+t • ξ) ss F.val))
    simp_rw [rayFlow_eq_flow]
    exact (varying_wall h ξ s).flow_vary ih (fun t ↦ entire_wall (h+t • ξ) s)
      (fun t ↦ entire_wallProduct (h+t • ξ) ss F.property)

private theorem hamiltonStep_as_wallProduct (h : Walls d) (ss : List ℚ) (F : Series) :
    hamiltonStep h ss F = wallProduct h ss (deckPull d (0,1) F) := by
  unfold hamiltonStep wallProduct
  congr 1
  ext j z
  simp [deckPull, Data.shift]

theorem hamiltonStep_vary (h ξ : Walls d) (ss : List ℚ) {F : Series} (hF : Entire F) :
    VarySeries (fun t ↦ hamiltonStep (h+t • ξ) ss F) := by
  simp_rw [hamiltonStep_as_wallProduct]
  let F' : entireSeries := ⟨deckPull d (0,1) F, entire_deckStep d hF⟩
  exact entire_vary_wallProduct h ξ ss F'

private theorem derivative_const_series (F : Series) : SeriesDerivative (fun _ : ℂ ↦ F) 0 0 := by
  intro j z
  simpa only [map_zero, Pi.zero_apply] using (hasDerivAt_const (0 : ℂ) (coeff j F z))

private theorem bracket_zero_left (F : Series) : bracket 0 F = 0 := by
  have h : dz (0 : Series) = 0 := by
    ext j z
    rw [coeff_dz, map_zero]
    simp
  simp [bracket, h, euler]

private theorem entire_iterate_bracket (H F : Series) (hH : Entire H) (hF : Entire F) (j : ℕ) :
    Entire ((bracket H)^[j] F) := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact entire_bracket hH ih

private theorem fixed_iterate_deriv (H : Series) (hH : Entire H)
    {F : ℂ → Series} {D : Series} (eF : ∀ t, Entire (F t))
    (hF : VarySeries F) (hd : SeriesDerivative F D 0) (j : ℕ) :
    SeriesDerivative (fun t ↦ (bracket H)^[j] (F t)) ((bracket H)^[j] D) 0 := by
  induction j with
  | zero => exact hd
  | succ j ih =>
    have hv := VarySeries.bracket_iterate_vary (VarySeries.const_series H) hF (fun _ ↦ hH) eF j
    have he := hv.dz_diff (fun t ↦ entire_iterate_bracket H (F t) hH (eF t) j)
    have hvar := ih.unique hv.hasDeriv
    rw [← hvar] at he
    have hh := (derivative_const_series H).bracket ih (by
      have hz : dz (0 : Series) = 0 := by
        ext k z
        rw [coeff_dz, map_zero]
        simp
      rw [hz]
      exact derivative_const_series (dz H)) he
    simpa only [Function.iterate_succ_apply', bracket_zero_left, zero_add] using hh

private theorem fixed_flow_deriv (H : Series) (hH : Entire H)
    {F : ℂ → Series} {D : Series} (eF : ∀ t, Entire (F t))
    (hF : VarySeries F) (hd : SeriesDerivative F D 0) :
    SeriesDerivative (fun t ↦ hamiltonFlow H (F t)) (hamiltonFlow H D) 0 := by
  intro k z
  simp only [hamiltonFlow, coeff_mk]
  exact HasDerivAt.fun_sum fun j _ ↦ (fixed_iterate_deriv H hH eF hF hd j k z).div_const _

private theorem scaled_flow_deriv (H : entireSeries) (hH : JetEq 1 H.val 0)
    {F : ℂ → Series} {D : Series} (eF : ∀ t, Entire (F t))
    (hF : VarySeries F) (hd : SeriesDerivative F D 0) :
    SeriesDerivative (fun t ↦ hamiltonFlow (t • H.val) (F t)) (D + bracket H.val (F 0)) 0 := by
  intro k z
  have hv (t : ℂ) : coeff k (hamiltonFlow (t • H.val) (F t)) z =
      ∑ j ∈ range (k+1), t^j * (coeff k ((bracket H.val)^[j] (F t)) z / j.factorial) := by
    let Ft : entireSeries := ⟨F t, eF t⟩
    have hh := congrFun (flow_scaled_eqBelow H Ft hH t k k (Nat.lt_succ_self k)) z
    rw [Subalgebra.coe_smul] at hh
    rw [hh]
    simp only [map_sum, Finset.sum_apply]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply, coeff_C_mul, Pi.mul_apply, coeff_divided]
    rfl
  simp_rw [hv, map_add, Pi.add_apply]
  have term (j : ℕ) : HasDerivAt
      (fun t : ℂ ↦ t^j * (coeff k ((bracket H.val)^[j] (F t)) z / j.factorial))
      (if j = 0 then coeff k D z else if j = 1 then coeff k (bracket H.val (F 0)) z else 0) 0 := by
    cases j with
    | zero => simpa using hd k z
    | succ j =>
      have he := ((hasDerivAt_id (0 : ℂ )).pow (j+1)).fun_mul
        ((fixed_iterate_deriv H.val H.property eF hF hd (j+1) k z).div_const (j+1).factorial)
      cases j with
      | zero => simpa using he
      | succ j => simpa [Nat.succ_ne_zero] using he
  have hh := HasDerivAt.fun_sum fun j (_ : j ∈ range (k+1)) ↦ term j
  convert hh using 1
  by_cases hk : k = 0
  · subst k
    simp [bracket_order hH (eqBelow_zero (F 0) 0) 0 Nat.zero_lt_one]
  · have hle : range 2 ⊆ range (k+1) := range_mono (by omega)
    rw [← sum_subset hle]
    · simp [sum_range_succ]
    · intro j _ hj
      have hj' : 2 ≤ j := by simp only [mem_range] at hj; omega
      simp only [ite_eq_right (show j ≠ 0 by omega), ite_eq_right (show j ≠ 1 by omega)]

private theorem rayFlow_deriv (h ξ : Walls d) (s : ℚ) {F : ℂ → Series} {D : Series}
    (eF : ∀ t, Entire (F t)) (hF : VarySeries F) (hd : SeriesDerivative F D 0) :
    SeriesDerivative (fun t ↦ rayFlow (h+t • ξ) s (F t))
      (rayFlow h s D + bracket (wall ξ s) (rayFlow h s (F 0))) 0 := by
  have hfac (t : ℂ) : rayFlow (h+t • ξ) s (F t) =
      hamiltonFlow (t • wall ξ s) (rayFlow h s (F t)) :=
    rayFlow_param h ξ s ⟨F t,eF t⟩ t
  simp_rw [hfac, rayFlow_eq_flow h s]
  have hv := (VarySeries.const_series (wall h s)).flow_vary hF (fun _ ↦ entire_wall h s) eF
  exact scaled_flow_deriv (wallElement ξ s) (wall_positive ξ s)
    (fun t ↦ entire_flow (entire_wall h s) (eF t) (wall_positive h s)) hv
    (fixed_flow_deriv _ (entire_wall h s) eF hF hd)

private theorem hamVariation_cons (h ξ : Walls d) (s : ℚ) (ss : List ℚ)
    (hs : (s::ss).Pairwise (· < ·)) :
    hamVariation h ξ (s::ss) = wall ξ s + rayFlow h s (hamVariation h ξ ss) := by
  classical
  have hp := List.pairwise_cons.mp hs
  have hnot : s ∉ ss := fun he ↦ (lt_irrefl s) (hp.1 s he)
  have he : ss.filter (fun t ↦ decide (t < s)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨htm, htl⟩ := List.mem_filter.mp ht
    exact (not_lt_of_ge (hp.1 t htm).le) (of_decide_eq_true htl)
  rw [hamVariation, List.toFinset_cons, sum_insert (by simpa using hnot)]
  simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, he, wallProduct]
  unfold hamVariation
  congr 1
  let W := wallAlgHom h s
  let U (t : ℚ) : entireSeries :=
    ⟨wallProduct h (ss.filter fun v ↦ decide (v < t)) (wall ξ t),
      entire_wallProduct h _ (entire_wall ξ t)⟩
  have hU : (∑ t ∈ ss.toFinset, U t).val =
      ∑ t ∈ ss.toFinset, wallProduct h (ss.filter fun v ↦ decide (v < t)) (wall ξ t) := by
    change entireSeries.val (∑ t ∈ ss.toFinset, U t) = _
    rw [map_sum]
    rfl
  change _ = rayFlow h s (∑ t ∈ ss.toFinset, wallProduct h (ss.filter fun v ↦ decide (v < t)) (wall ξ t))
  rw [← hU]
  change _ = entireSeries.val (W (∑ t ∈ ss.toFinset, U t))
  rw [map_sum]
  rw [map_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  have hst := hp.1 t (List.mem_toFinset.mp ht)
  simp only [decide_eq_true hst]
  rfl

private theorem bracket_add_left_entire (H F G : Series) (hH : Entire H) (hF : Entire F) (hG : Entire G) :
    bracket (H+F) G = bracket H G + bracket F G := by
  let H' : entireSeries := ⟨H,hH⟩
  let F' : entireSeries := ⟨F,hF⟩
  let G' : entireSeries := ⟨G, hG⟩
  have hh := congrArg Subtype.val (map_add (hamiltonianDerivation G') H' F')
  simp only [hamiltonianDerivation_apply, Subalgebra.coe_add] at hh
  change bracket G (H+F) = bracket G H + bracket G F at hh
  rw [bracket_antisymm (H+F), hh, neg_add, ← bracket_antisymm H, ← bracket_antisymm F]
theorem wallProduct_deriv (h ξ : Walls d) (ss : List ℚ) (hs : ss.Pairwise (· < ·))
    {F : Series} (hF : Entire F) :
    SeriesDerivative (fun t : ℂ ↦ wallProduct (h+t • ξ) ss F)
      (bracket (hamVariation h ξ ss) (wallProduct h ss F)) 0 := by
  induction ss with
  | nil =>
    simp only [hamVariation, List.toFinset_nil, sum_empty, wallProduct, List.foldr_nil, bracket_zero_left]
    exact derivative_const_series F
  | cons s ss ih =>
    let F' : entireSeries := ⟨F,hF⟩
    let V := fun t : ℂ ↦ wallProduct (h+t • ξ) ss F
    let E := bracket (hamVariation h ξ ss) (wallProduct h ss F)
    have hV : VarySeries V := entire_vary_wallProduct h ξ ss F'
    have hD : SeriesDerivative V E 0 := ih (List.pairwise_cons.mp hs).2
    have h0 : V 0 = wallProduct h ss F := by simp [V]
    have hh := rayFlow_deriv h ξ s (fun t ↦ entire_wallProduct (h+t • ξ) ss hF) hV hD
    change SeriesDerivative (fun t : ℂ ↦ rayFlow (h+t • ξ) s (V t))
      (rayFlow h s E + bracket (wall ξ s) (rayFlow h s (V 0))) 0 at hh
    rw [h0] at hh
    change SeriesDerivative (fun t ↦ rayFlow (h+t • ξ) s (V t))
      (bracket (hamVariation h ξ (s::ss)) (rayFlow h s (wallProduct h ss F))) 0
    rw [hamVariation_cons h ξ s ss hs, bracket_add_left_entire, add_comm]
    · have he := flow_poisson (entire_wall h s) (hamVariation_entire h ξ ss)
        (entire_wallProduct h ss hF) (wall_positive h s)
      simp only [← rayFlow_eq_flow h s] at he
      rw [← he]
      exact hh
    · exact entire_wall ξ s
    · rw [rayFlow_eq_flow]
      exact entire_flow (entire_wall h s) (hamVariation_entire h ξ ss) (wall_positive h s)
    · rw [rayFlow_eq_flow]
      exact entire_flow (entire_wall h s) (entire_wallProduct h ss hF) (wall_positive h s)

/-- In an increasing list of slopes the infinitesimal standard deck map is
Hamiltonian, with the inserted variations given by hamVariation. -/
theorem hamiltonStep_deriv (h ξ : Walls d) (ss : List ℚ) (hs : ss.Pairwise (· < ·))
    {F : Series} (hF : Entire F) :
    SeriesDerivative (fun t : ℂ ↦ hamiltonStep (h+t • ξ) ss F)
      (bracket (hamVariation h ξ ss) (hamiltonStep h ss F)) 0 := by
  simp_rw [hamiltonStep_as_wallProduct]
  exact wallProduct_deriv h ξ ss hs (entire_deckStep d hF)

theorem variation_hamiltonStep (h ξ : Walls d) (ss : List ℚ) (hs : ss.Pairwise (· < ·))
    {F : Series} (hF : Entire F) :
    variation (fun t ↦ hamiltonStep (h+t • ξ) ss F) =
      bracket (hamVariation h ξ ss) (hamiltonStep h ss F) :=
  (hamiltonStep_vary h ξ ss hF).hasDeriv.unique (hamiltonStep_deriv h ξ ss hs hF)

end FormalNeighborhoods
