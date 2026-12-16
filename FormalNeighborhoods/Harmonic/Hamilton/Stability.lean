module

public import FormalNeighborhoods.Harmonic.Hamilton.Bounds

/-! Stability of transport for varying paths and varying initial data on compact discs. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter MeasureTheory Set
open scoped Interval Topology

/-- A bound on the sizes of coefficients through the fixed order on a base disc. -/
def DiscBound (m : ℕ) (R C : ℝ) (F : entireSeries) : Prop :=
  ∀ j ≤ m, ∀ z : ℂ, ‖z‖ ≤ R → ‖coeff j F.val z‖ ≤ C

/-- An integrated bound on the sizes of the coefficients of a Hamiltonian path on a base disc. -/
def PathBound (m : ℕ) (a b R C : ℝ) (B : HamiltonPath) : Prop :=
  ∀ j ≤ m, MassBound a b R C (fun t ↦ coeff j (B.field t))

/-- The pointwise difference of two Hamiltonian paths. -/
def HamiltonPath.diff (B A : HamiltonPath) : HamiltonPath where
  field t := B.field t - A.field t
  positive t := by rw [map_sub,B.positive,A.positive,sub_zero]
  entire t := entireSeries.sub_mem (B.entire t) (A.entire t)
  continuous m := by
    simp only [map_sub,Pi.sub_apply]
    exact (B.continuous m).sub (A.continuous m)

variable {m : ℕ} {a b R C D : ℝ} {B A : HamiltonPath} {F G : entireSeries}

theorem DiscBound.mono (h : DiscBound m R C F) {k : ℕ} (hk : k ≤ m)
    {r : ℝ} (hr : r ≤ R) (hc : C ≤ D) : DiscBound k r D F :=
  fun _ hj _ hz ↦ (h _ (hj.trans hk) _ (hz.trans hr)).trans hc

theorem PathBound.mono (h : PathBound m a b R C B) {k : ℕ} (hk : k ≤ m)
    {r : ℝ} (hr : r ≤ R) (hc : C ≤ D) : PathBound k a b r D B :=
  fun _ hj ↦ ((h _ (hj.trans hk)).radius hr).mono hc

/-- The order-dependent coefficient in the disc estimate for the Hamiltonian bracket. -/
def bracketCost (m : ℕ) : ℝ := ‖kappa⁻¹‖ * m * (m + (m : ℝ))

theorem bracketCost_nonneg (m : ℕ) : 0 ≤ bracketCost m := by
  unfold bracketCost
  positivity

theorem PathBound.bracket (h : PathBound m a b (R + 1) C B)
    {L : ℝ → entireSeries} (hl : ∀ t ∈ uIcc a b, DiscBound (m-1) (R + 1) D (L t))
    (hD : 0 ≤ D) :
    MassBound a b R (bracketCost m * C * D)
      (fun t ↦ coeff m (bracket (B.field t) (L t).val)) := by
  let f (j : Fin m) (t : ℝ) (z : ℂ) :=
    ((m - j.val : ℕ) : ℂ) * coeff (m - j.val) (B.field t) z *
        deriv (coeff j.val (L t).val) z -
      deriv (coeff (m - j.val) (B.field t)) z * ((j.val : ℂ) * coeff j.val (L t).val z)
  have term (j : Fin m) : MassBound a b R (m * D * C + m * D * C) (f j) := by
    have H := h (m - j.val) (Nat.sub_le _ _)
    have h₁ := H.radius (show R ≤ R + 1 by linarith)
    have h₂ := H.deriv (R := R) (fun t z ↦ (B.entire t _ z).differentiableAt)
    apply MassBound.sub
    · apply h₁.scale (by positivity)
      intro t ht z hz
      have hd := disc_deriv (F := coeff j.val (L t).val)
        (fun w ↦ ((L t).property _ w).differentiableAt)
        (hl t ht j.val (by omega)) z hz
      simp only [norm_mul, Complex.norm_natCast]
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) hd (norm_nonneg _) (by positivity))
        (norm_nonneg _)
    · apply h₂.scale (by positivity)
      intro t ht z hz
      simp only [norm_mul, Complex.norm_natCast]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (Nat.cast_le.mpr j.isLt.le) (hl t ht j.val (by omega) z (by linarith))
          (norm_nonneg _) (by positivity)) (norm_nonneg _)
  have hs := MassBound.sum Finset.univ f (fun j _ ↦ term j)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  rw [show bracketCost m * C * D = ‖kappa⁻¹‖ * (m * (m * D * C + m * D * C)) by
    unfold bracketCost; ring]
  apply hs.scale (norm_nonneg _)
  intro t ht z hz
  rw [coeff_bracket_forcing B (fun t ↦ (L t).val) m t z]
  unfold transportForcing
  rw [norm_mul]

theorem coeff_transport_zero (B : HamiltonPath) (a t : ℝ) (F : entireSeries) :
    coeff 0 (transport B a t F).val = coeff 0 F.val := by
  funext z
  rw [coeff_transport_eq_integral]
  simp_rw [coeff_bracket_forcing B (fun r ↦ (transport B a r F).val)]
  simp [transportForcing]

theorem bracket_transport_diff (A B : HamiltonPath) (F G : entireSeries) (t : ℝ) :
    bracket (B.field t) F.val - bracket (A.field t) G.val =
      bracket (B.field t) (F - G).val + bracket ((B.diff A).field t) G.val := by
  let X : entireSeries := ⟨B.field t, B.entire t⟩
  let Y : entireSeries := ⟨A.field t, A.entire t⟩
  have e : poissonBracket X F - poissonBracket Y G =
      poissonBracket X (F-G) + poissonBracket (X-Y) G := by
    rw [map_sub,map_sub,LinearMap.sub_apply]
    abel
  simpa only [Subalgebra.coe_add,Subalgebra.coe_sub,poissonBracket_apply] using!
    congrArg Subtype.val e

theorem transport_diff_step {ε K : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hB : PathBound m a b (R + 1) C B)
    (hBA : PathBound m a b (R + 1) ε (B.diff A))
    (hFG : DiscBound m R ε (F-G))
    (hG : ∀ t ∈ uIcc a b, DiscBound (m-1) (R+1) K (transport A a t G))
    (hD : ∀ t ∈ uIcc a b, DiscBound (m-1) (R+1) (K*ε) (transport B a t F - transport A a t G))
    {t : ℝ} (ht : t ∈ uIcc a b) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖coeff m (transport B a t F - transport A a t G).val z‖ ≤
      (1 + bracketCost m * C * K + bracketCost m * K) * ε := by
  have h := (hB.bracket hD (by positivity)).add (hBA.bracket hG hK)
  have he := h.integral left_mem_uIcc ht hz
  simp only [← Pi.add_apply, ← map_add, ← bracket_transport_diff, map_sub, Pi.sub_apply] at he
  rw [intervalIntegral.integral_sub
    ((continuous_transport_bracket B a F m z).intervalIntegrable _ _)
    ((continuous_transport_bracket A a G m z).intervalIntegrable _ _)] at he
  have hi := hFG m le_rfl z hz
  simp only [Subalgebra.coe_sub, map_sub, Pi.sub_apply] at hi ⊢
  rw [coeff_transport_eq_integral, coeff_transport_eq_integral, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add hi he).trans (le_of_eq (by ring)))

/-- Uniform transport and difference bounds. The disc enlargement depends only on
the truncation, and the same constant works for every subinterval ending at `t`. -/
theorem transport_stability (m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {a b R ε : ℝ} {B A : HamiltonPath} {F G : entireSeries},
      0 ≤ ε → PathBound m a b (R+m) C B → PathBound m a b (R+m) C A →
      PathBound m a b (R+m) ε (B.diff A) → DiscBound m (R+m) C G →
      DiscBound m (R+m) ε (F-G) → ∀ t ∈ uIcc a b,
        DiscBound m R K (transport A a t G) ∧
        DiscBound m R (K*ε) (transport B a t F - transport A a t G) := by
  induction m with
  | zero =>
    refine ⟨C + 1,by positivity,?_⟩
    intro a b R ε B A F G hε _ _ _ hG hFG t ht
    simp only [Nat.cast_zero, add_zero] at hG hFG
    constructor
    · intro j hj z hz
      rw [Nat.eq_zero_of_le_zero hj, coeff_transport_zero]
      exact (hG _ le_rfl z hz).trans (by linarith)
    · intro j hj z hz
      rw [Nat.eq_zero_of_le_zero hj, Subalgebra.coe_sub, map_sub, coeff_transport_zero,
        coeff_transport_zero, ← map_sub]
      exact (hFG _ le_rfl z hz).trans (by nlinarith)
  | succ m ih =>
    obtain ⟨K,hK,ih⟩ := ih
    let L := bracketCost (m+1)
    have hL : 0 ≤ L := bracketCost_nonneg _
    let N := K + C + 1 + L * C * K + L * K
    have hKN : K ≤ N := by unfold N; nlinarith [mul_nonneg (mul_nonneg hL hC) hK]
    refine ⟨N,hK.trans hKN,?_⟩
    intro a b R ε B A F G hε hB hA hBA hG hFG t ht
    have hr : R+1+(m : ℝ) ≤ R + ↑(m+1) := by push_cast; linarith
    have hr' : R + 1 ≤ R + ↑(m+1) := by push_cast; linarith
    have hh := ih hε (hB.mono (Nat.le_succ m) hr le_rfl) (hA.mono (Nat.le_succ m) hr le_rfl)
      (hBA.mono (Nat.le_succ m) hr le_rfl) (hG.mono (Nat.le_succ m) hr le_rfl)
      (hFG.mono (Nat.le_succ m) hr le_rfl)
    constructor
    · intro j hj z hz
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · rw [coeff_transport_eq_integral]
        have e := (hA.mono le_rfl hr' le_rfl).bracket (L := fun s ↦ transport A a s G)
          (fun s hs ↦ (hh s hs).1) hK
        refine (norm_add_le _ _).trans ((add_le_add (hG _ le_rfl z (by linarith))
          (e.integral left_mem_uIcc ht hz)).trans ?_)
        change C + L * C * K ≤ N
        unfold N
        nlinarith
      · exact (hh t ht).1.mono (Nat.le_of_lt_succ hj) (by linarith : R ≤ R+1) hKN j le_rfl z hz
    · intro j hj z hz
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · apply (transport_diff_step hK hε (hB.mono le_rfl hr' le_rfl) (hBA.mono le_rfl hr' le_rfl)
          (hFG.mono le_rfl (by linarith : R ≤ _) le_rfl) (fun s hs ↦ (hh s hs).1)
          (fun s hs ↦ (hh s hs).2) ht hz).trans
        apply mul_le_mul_of_nonneg_right _ hε
        change 1 + L * C * K + L * K ≤ N
        unfold N
        linarith
      · exact (hh t ht).2.mono (Nat.le_of_lt_succ hj) (by linarith : R ≤ R+1)
          (mul_le_mul_of_nonneg_right hKN hε) j le_rfl z hz

theorem discBound_exists (m : ℕ) (R : ℝ) (F : entireSeries) :
    ∃ C : ℝ, 0 ≤ C ∧ DiscBound m R C F := by
  have h (j : Fin (m+1)) := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (f := coeff j.val F.val) (fun z _ ↦ (F.property _ z).continuousAt.continuousWithinAt)
  choose c hc using h
  obtain ⟨C,hC⟩ := Finite.exists_le c
  refine ⟨max 0 C,le_max_left _ _,fun j hj z hz ↦ ?_⟩
  let k : Fin (m+1) := ⟨j,by omega⟩
  exact (hc k z (by simpa using hz)).trans ((hC k).trans (le_max_right _ _))

theorem pathBound_exists (m : ℕ) (a b R : ℝ) (B : HamiltonPath) :
    ∃ C : ℝ, 0 ≤ C ∧ PathBound m a b R C B := by
  have h (j : Fin (m+1)) :
      ∃ D, MassBound a b R D (fun t ↦ coeff j.val (B.field t)) := by
    obtain ⟨K,hK⟩ := ((show IsCompact (uIcc a b) from isCompact_uIcc).prod (isCompact_closedBall (0 : ℂ) R)).exists_bound_of_continuousOn (B.continuous j.val).continuousOn
    exact ⟨_,fun _ ↦ K,continuous_const,fun t ht z hz ↦
      hK (t,z) ⟨ht,by simpa using hz⟩,le_rfl⟩
  choose c hc using h
  obtain ⟨C,hC⟩ := Finite.exists_le c
  refine ⟨max 0 C,le_max_left _ _,fun j hj ↦ ?_⟩
  let k : Fin (m+1) := ⟨j,by omega⟩
  exact (hc k).mono ((hC k).trans (le_max_right _ _))

/-- The Hamiltonian path identically equal to zero. -/
def HamiltonPath.zero : HamiltonPath where
  field _ := 0
  positive _ := map_zero _
  entire _ := Entire.zero
  continuous _ := by simp; exact continuous_const

theorem transport_zero_path (a b : ℝ) (F : entireSeries) :
    transport HamiltonPath.zero a b F = F := by
  have h : SolvesTransport HamiltonPath.zero a F.val (fun _ ↦ F.val) := by
    refine ⟨rfl,fun m t z ↦ ?_⟩
    have e : bracket (HamiltonPath.zero.field t) F.val = 0 := by
      rw [show HamiltonPath.zero.field t = (0 : entireSeries).val from rfl,
        ← poissonBracket_apply,map_zero,LinearMap.zero_apply]
      rfl
    rw [e,map_zero,Pi.zero_apply]
    exact hasDerivAt_const _ _
  exact Subtype.ext (congrFun (transport_unique (transport_solves _ a F) h) b)

theorem massBound_zero (a b R : ℝ) (h : 0 ≤ C) :
    MassBound a b R C (fun _ _ ↦ 0) :=
  ⟨fun _ ↦ 0,continuous_const,by simp,by simpa⟩

theorem transport_lipschitz (m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {a b R ε : ℝ} {B : HamiltonPath} {F G : entireSeries},
      0 ≤ ε → PathBound m a b (R+m) C B → DiscBound m (R+m) ε (F-G) →
      DiscBound m R (K*ε) (transport B a b F - transport B a b G) := by
  obtain ⟨K,hK,h⟩ := transport_stability m hC
  refine ⟨K+1,by positivity,?_⟩
  intro a b R ε B F G hε hB hFG
  have hBB : PathBound m a b (R+m) ε (B.diff B) := by
    intro j _
    simp only [HamiltonPath.diff,sub_self,map_zero]
    exact massBound_zero _ _ _ hε
  have hz : DiscBound m (R+m) C 0 := by
    intro j _ z _
    simpa using hC
  have hd : DiscBound m (R+m) ε (F-G-0) := by rwa [sub_zero]
  have e := (h hε hB hB hBB hz hd b right_mem_uIcc).2
  simp only [← transportAlgEquiv_apply,map_sub,map_zero,sub_zero] at e ⊢
  exact e.mono le_rfl le_rfl (by nlinarith)

end FormalNeighborhoods
