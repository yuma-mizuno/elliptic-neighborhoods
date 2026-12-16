module

public import FormalNeighborhoods.Harmonic.Projection.Forced.Basic
public import FormalNeighborhoods.Harmonic.Projection.RelativeHamiltonian
public import FormalNeighborhoods.Harmonic.Hamilton.Strict.Transport

/-!
# Variation of the period operator

Horizontal transport over one period combines with the deck action to give a period operator.
Its derivative and that of the vertical transport can be compared through the period conjugacy
on the coefficient algebra.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries

variable {d : Data} {b : ℝ}

theorem deckStep_base (d : Data) : deckPull d (0, 1) Series.base = C (fun z ↦ z + d.τ) := by
  ext j z
  cases j <;> simp [deckPull, Series.base, Data.shift, coeff_C]

private theorem dz_deckStep_base (d : Data) : dz (deckPull d (0, 1) Series.base) = 1 := by
  ext j z
  rw [deckStep_base, coeff_dz, coeff_C, coeff_one]
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_ne_zero, ite_false]
    exact deriv_const z 0

private theorem euler_deckStep_base (d : Data) : euler (deckPull d (0, 1) Series.base) = 0 := by
  ext j z
  rw [deckStep_base, coeff_euler, coeff_C, map_zero]
  cases j <;> simp

theorem bracket_deckStep_base (d : Data) (H : Series) :
    bracket H (deckPull d (0, 1) Series.base) = C (fun _ ↦ kappa⁻¹) * euler H := by
  rw [bracket, dz_deckStep_base, euler_deckStep_base, mul_one, mul_zero, sub_zero]

theorem hamiltonStep_X_one (h : Walls d) (ss : List ℚ) (z : ℂ) :
    coeff 1 (hamiltonStep h ss X) z = d.factor (0,1) z := by
  induction ss with
  | nil => simp [hamiltonStep]
  | cons s ss ih =>
    have ha : JetEq 1 (hamiltonStep h ss X) 0 :=
      (eqBelow_one_iff _ _).mpr (by funext w; simp [coeff_zero_hamiltonStep])
    change coeff 1 (rayFlow h s (hamiltonStep h ss X)) z = _
    rw [rayFlow_eq_flow, flow_identity_below Nat.one_pos (wall_positive h s) ha 1 (by decide), ih]

theorem verticalOperator_order (hs : Irrational b) (y : ℝ) (h : Walls d)
    (m : ℕ) (F : entireSeries) (hf : JetEq m F.val 0) :
    JetEq (m+1) (verticalOperator hs y h F).val F.val :=
  verticalLimit_order (gaussian_smallTail (completion_spec h) hs) y F hf

theorem verticalOperator_poisson (hs : Irrational b) (y : ℝ) (h : Walls d)
    (F G : entireSeries) :
    verticalOperator hs y h (poissonBracket F G) =
      poissonBracket (verticalOperator hs y h F) (verticalOperator hs y h G) :=
  verticalLimit_poisson (gaussian_smallTail (completion_spec h) hs) y F G

theorem verticalOperator_base (hs : Irrational b) (y : ℝ) (h : Walls d) :
    PeriodicSeries ((verticalOperator hs y h entireBase).val - Series.base) := by
  have he : deckPull d (1,0) entireBase.val = (entireBase+1).val := by
    change deckPull d (1,0) Series.base = Series.base + 1
    rw [deckPull_int_base,Int.cast_one,show C (fun _ : ℂ ↦ (1 : ℂ)) = 1 from map_one C]
  have e := standardTransport_int (completion_spec h) hs y b 1 entireBase (entireBase+1) he
  rw [map_add,map_one,standardTransport_apply,transport_refl] at e
  change deckPull d (1,0) (verticalOperator hs y h entireBase).val =
    (verticalOperator hs y h entireBase + 1).val at e
  intro j z
  have hs' (A : Series) (ha : deckPull d (1,0) A = A + 1) :
      coeff j A (z+1) = coeff j A z + coeff j (1 : Series) z := by
    simpa only [coeff_deckPull_int,Int.cast_one,map_add,Pi.add_apply] using
      congrFun (congrArg (coeff j) ha) z
  rw [map_sub,Pi.sub_apply,Pi.sub_apply,hs' _ e,hs' Series.base he,add_sub_add_right_eq_sub]

theorem vertical_infinitesimal (hs : Irrational b) (y : ℝ) (h ξ : Walls d) :
    ∃ K : entireSeries, JetEq 1 K.val 0 ∧ PeriodicSeries K.val ∧
      Infinitesimal (fun t : ℂ ↦ verticalOperator hs y (h+t • ξ)) K := by
  let V := fun t : ℂ ↦ verticalOperator hs y (h+t • ξ)
  have ho := fun t : ℂ ↦ verticalOperator_order hs y (h+t • ξ)
  have hp := fun t : ℂ ↦ verticalOperator_poisson hs y (h+t • ξ)
  have hv : VaryOperator V := varies_vertical hs y h ξ
  obtain ⟨K,hK,he,hp'⟩ := exists_relativeHamiltonian (V 0) hv.delta (ho 0) (hp 0)
    (hv.delta_order ho) (hv.delta_poisson hp)
  refine ⟨K,hK,hp' (verticalOperator_base hs y _) ?_,fun F ↦ ?_⟩
  · intro j z
    have hh (t : ℂ) := verticalOperator_base hs y (h+t • ξ) j z
    have hd (w : ℂ) := (hv.hasDeriv entireBase j w).sub_const (coeff j Series.base w)
    apply (hd (z+1)).unique
    simp only [map_sub,Pi.sub_apply] at hh
    simp_rw [show ∀ t, coeff j (V t entireBase).val (z+1) - coeff j Series.base (z+1) =
      coeff j (V t entireBase).val z - coeff j Series.base z from hh]
    exact hd z
  · rw [← he]
    exact hv.hasDeriv _

/-- The horizontal Gaussian Hamiltonian path associated with the affine line in wall data. -/
def linePath (h ξ : Walls d) (y : ℝ) (t : ℂ) : HamiltonPath :=
  (gaussianRectangle d (completion_spec (h+t • ξ))).horizontalPath y

theorem varies_linePath (h ξ : Walls d) (y : ℝ) :
    Varies (fun t ↦ (linePath h ξ y t).field) := by
  intro j
  exact (finiteVariation_gaussianHorizontal h ξ j).comp fun q : ℝ × ℂ ↦ ((q.1,y),q.2)

theorem linePath_zero (h ξ : Walls d) (y : ℝ) :
    linePath h ξ y 0 = (gaussianRectangle d (completion_spec h)).horizontalPath y := by
  simp [linePath]

/-- The deck step followed by horizontal transport over one period at the chosen depth. -/
def periodOperator (b y : ℝ) (h : Walls d) : entireSeries →ₐ[ℂ] entireSeries :=
  (transportAlgEquiv ((gaussianRectangle d (completion_spec h)).horizontalPath y)
    (b-1) b).toAlgHom.comp (deckStepAlgHom d)

theorem periodOperator_apply (b y : ℝ) (h : Walls d) (F : entireSeries) :
    periodOperator b y h F =
      transport ((gaussianRectangle d (completion_spec h)).horizontalPath y)
        (b-1) b (deckStepAlgHom d F) :=
  transportAlgEquiv_apply _ _ _ _

theorem periodOperator_poisson (b y : ℝ) (h : Walls d) (F G : entireSeries) :
    periodOperator b y h (poissonBracket F G) =
      poissonBracket (periodOperator b y h F) (periodOperator b y h G) := by
  have e : deckStepAlgHom d (poissonBracket F G) =
      poissonBracket (deckStepAlgHom d F) (deckStepAlgHom d G) :=
    by
      apply Subtype.ext
      rw [poissonBracket_apply]
      change deckPull d (0,1) (poissonBracket F G).val = _
      rw [poissonBracket_apply]
      exact deckStep_bracket d F.property G.property
  rw [periodOperator_apply,periodOperator_apply,periodOperator_apply,e,transport_poisson]

theorem periodOperator_filtered (b y : ℝ) (h : Walls d) :
    FilteredOperator (periodOperator b y h) := by
  intro m F G hf
  rw [periodOperator_apply,periodOperator_apply]
  exact JetEq.transport (F := deckStepAlgHom d F) (G := deckStepAlgHom d G)
    (hf.deckPull d (0,1)) _ _ _

/-- The Hamiltonian of the first variation of horizontal transport over the period. -/
def horizontalVariation (b y : ℝ) (h ξ : Walls d) : entireSeries :=
  Forced.solution ((gaussianRectangle d (completion_spec h)).horizontalPath y)
    (variationPath _ (varies_linePath h ξ y)) (b-1) b

theorem period_infinitesimal (b y : ℝ) (h ξ : Walls d) :
    Infinitesimal (fun t : ℂ ↦ periodOperator b y (h+t • ξ)) (horizontalVariation b y h ξ) := by
  intro F
  have he := transport_infinitesimal _ (varies_linePath h ξ y) (b-1) b (deckStepAlgHom d F)
  unfold horizontalVariation
  rw [← linePath_zero h ξ]
  exact he

theorem period_conjugacy (hs : Irrational b) (y : ℝ) (h : Walls d) {m : ℕ} {ss : List ℚ}
    (hss : IsSlopeList d (-b * d.n) m ss) (F : entireSeries) :
    JetEq (m+1) (periodOperator b y h (verticalOperator hs y h F)).val
      (verticalOperator hs y h (hamiltonStepAlgHom h ss F)).val := by
  rw [periodOperator_apply]
  have he := gaussian_conjugacy (completion_spec h) (horizontalApproximation (completion_spec h))
    hs hss y F
  unfold gaussianPeriod at he
  rw [sub_add_cancel] at he
  exact he


theorem Infinitesimal.comp {U V : ℂ → entireSeries →ₐ[ℂ] entireSeries}
    {K J : entireSeries} (hu : Infinitesimal U K) (hv : Infinitesimal V J)
    (hfil : ∀ t, FilteredOperator (U t)) (hf : VaryOperator V)
    (hp : ∀ F G, U 0 (poissonBracket F G) = poissonBracket (U 0 F) (U 0 G)) :
    Infinitesimal (fun t ↦ (U t).comp (V t)) (K + U 0 J) := by
  intro F
  have e := hu.moving (F := fun t ↦ V t F) hfil (hf F) (hv F)
  rw [hp,← LinearMap.add_apply,← map_add] at e
  exact e

theorem eqBelow_sub {n : ℕ} {F G : Series} :
    JetEq n (F-G) 0 ↔ JetEq n F G := by
  simp only [JetEq,map_sub,map_zero,sub_eq_zero]

private theorem hamiltonian_unique (d : Data) {Z H : entireSeries} {n : ℕ}
    (hz : JetEq 1 Z.val (deckStepAlgHom d entireBase).val) (hh : JetEq 1 H.val 0)
    (he : JetEq n (poissonBracket H Z).val 0) : JetEq n H.val 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj0 : j = 0
    · exact hh _ (by omega)
    have h₀ : JetEq j H.val 0 := fun k hk ↦ ih k hk (by omega)
    have h₁ : JetEq 1 (Z - deckStepAlgHom d entireBase).val 0 := eqBelow_sub.mpr hz
    have e := bracket_order h₀ h₁ j (Nat.lt_succ_self _)
    rw [← poissonBracket_apply,map_sub,Subalgebra.coe_sub,map_sub,he j hj,
      map_zero,zero_sub,neg_eq_zero,poissonBracket_apply] at e
    change coeff j (bracket H.val (deckPull d (0,1) Series.base)) = _ at e
    rw [bracket_deckStep_base,coeff_C_mul,coeff_euler] at e
    funext z
    have ez := congrFun e z
    simp only [Pi.mul_apply,Pi.natCast_apply,Pi.zero_apply,mul_eq_zero,
      inv_eq_zero,kappa_ne_zero,Nat.cast_eq_zero,hj0,false_or] at ez
    simpa only [map_zero,Pi.zero_apply] using ez

theorem Infinitesimal.compare {U V : ℂ → entireSeries →ₐ[ℂ] entireSeries}
    {K J : entireSeries} {n : ℕ} (d : Data) (hu : Infinitesimal U K) (hv : Infinitesimal V J)
    (hK : JetEq 1 K.val 0) (hJ : JetEq 1 J.val 0)
    (hz : JetEq 1 (U 0 entireBase).val (deckStepAlgHom d entireBase).val)
    (he : ∀ t, JetEq n (U t entireBase).val (V t entireBase).val) :
    JetEq n K.val J.val := by
  have hd : JetEq n (poissonBracket K (U 0 entireBase)).val
      (poissonBracket J (V 0 entireBase)).val := by
    intro j hj
    funext z
    have e := hu entireBase j z
    simp_rw [fun t ↦ he t j hj] at e
    exact e.unique (hv entireBase j z)
  have he' : JetEq n (poissonBracket J (U 0 entireBase)).val
      (poissonBracket J (V 0 entireBase)).val := by
    rw [poissonBracket_apply,poissonBracket_apply]
    exact (JetEq.refl _).bracket (he 0)
  apply eqBelow_sub.mp
  apply hamiltonian_unique (H := K-J) d hz (eqBelow_sub.mpr (hK.trans hJ.symm))
  rw [map_sub,LinearMap.sub_apply,Subalgebra.coe_sub]
  exact eqBelow_sub.mpr (hd.trans he'.symm)


/-- The derivatives of the transport and period operators obey the infinitesimal form of their
conjugacy. -/
theorem differentiated_conjugacy (hs : Irrational b) (y : ℝ) (h ξ : Walls d)
    {m : ℕ} {ss : List ℚ} (hss : IsSlopeList d (-b * d.n) m ss) {K W : entireSeries}
    (hK : JetEq 1 K.val 0) (hW : JetEq 1 W.val 0)
    (hV : Infinitesimal (fun t : ℂ ↦ verticalOperator hs y (h+t • ξ)) K)
    (hS : Infinitesimal (fun t : ℂ ↦ hamiltonStepAlgHom (h+t • ξ) ss) W)
    (hvS : VaryOperator (fun t : ℂ ↦ hamiltonStepAlgHom (h+t • ξ) ss)) :
    JetEq (m+1) (horizontalVariation b y h ξ + periodOperator b y h K).val
      (K + verticalOperator hs y h W).val := by
  have hp := (period_infinitesimal b y h ξ).comp hV (fun _ ↦ periodOperator_filtered _ _ _)
    (varies_vertical hs y h ξ) (periodOperator_poisson _ _ _)
  have hq := hV.comp hS (fun _ ↦ filteredOperator_of_order _ (verticalOperator_order hs y _))
    hvS (verticalOperator_poisson hs y _)
  have hp₁ (h : Walls d) : JetEq 1 (periodOperator b y h K).val 0 := by
    have e := periodOperator_filtered b y h (F := K) (G := 0) hK
    rwa [map_zero,Subalgebra.coe_zero] at e
  have hq₁ (h : Walls d) : JetEq 1 (verticalOperator hs y h W).val 0 :=
    ((verticalOperator_order hs y h 1 W hW).mono (by decide)).trans hW
  have hz (h : Walls d) : JetEq 1 (periodOperator b y h (verticalOperator hs y h entireBase)).val
      (deckStepAlgHom d entireBase).val := by
    apply (periodOperator_filtered b y h (verticalOperator_order hs y h 0 entireBase
      (eqBelow_zero _ _))).trans
    rw [periodOperator_apply]
    exact transport_order _ _ _ _ (eqBelow_zero _ _)
  have e := hp.compare d hq (by
    rw [Subalgebra.coe_add]
    simpa only [add_zero] using (show JetEq 1 (horizontalVariation b y h ξ).val 0 from
      Forced.positive _ _ _ _).add (hp₁ (h+(0:ℂ) • ξ))) (by
    rw [Subalgebra.coe_add]
    simpa only [add_zero] using hK.add (hq₁ (h+(0:ℂ) • ξ))) (hz _)
    (n := m+1) (fun _ ↦ period_conjugacy hs y _ hss entireBase)
  simpa only [zero_smul,add_zero] using e

end FormalNeighborhoods
