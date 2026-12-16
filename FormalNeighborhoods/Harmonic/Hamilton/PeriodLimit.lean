module

public import FormalNeighborhoods.Harmonic.Hamilton.Vertical.Limit
public import FormalNeighborhoods.Harmonic.Hamilton.Vertical.Bounds
public import FormalNeighborhoods.Harmonic.Hamilton.Deck

/-! The vertical limit is Poisson and conjugates the limiting period to the finite one. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set
open scoped Topology

variable {B : HamiltonPath} {F G : entireSeries} {m : ℕ}

/-- Convergence at every base point of every transverse coefficient as the real parameter tends to
infinity. -/
def PointLimit (X : ℝ → Series) (L : Series) : Prop :=
  ∀ (m : ℕ) (z : ℂ), Tendsto (fun t ↦ coeff m (X t) z) atTop (𝓝 (coeff m L z))

namespace PointLimit

variable {X Y : ℝ → Series} {L K : Series}

theorem unique (hx : PointLimit X L) (hy : PointLimit X K) : L = K :=
  PowerSeries.ext fun m ↦ funext fun z ↦ tendsto_nhds_unique (hx m z) (hy m z)

theorem const (L : Series) : PointLimit (fun _ ↦ L) L :=
  fun _ _ ↦ tendsto_const_nhds

theorem add (hx : PointLimit X L) (hy : PointLimit Y K) :
    PointLimit (fun t ↦ X t + Y t) (L+K) := by
  intro m z
  simp only [map_add,Pi.add_apply]
  exact (hx m z).add (hy m z)

theorem sub (hx : PointLimit X L) (hy : PointLimit Y K) :
    PointLimit (fun t ↦ X t - Y t) (L-K) := by
  intro m z
  simp only [map_sub,Pi.sub_apply]
  exact (hx m z).sub (hy m z)

theorem mul (hx : PointLimit X L) (hy : PointLimit Y K) :
    PointLimit (fun t ↦ X t * Y t) (L*K) := by
  intro m z
  simp only [coeff_mul,Finset.sum_apply,Pi.mul_apply]
  exact tendsto_finsetSum _ fun p _ ↦ (hx p.1 z).mul (hy p.2 z)

theorem euler (hx : PointLimit X L) :
    PointLimit (fun t ↦ FormalNeighborhoods.euler (X t)) (FormalNeighborhoods.euler L) := by
  intro m z
  simp only [coeff_euler, Pi.mul_apply]
  exact tendsto_const_nhds.mul (hx m z)

end PointLimit

theorem point_vertical (h : B.SmallTail) (y : ℝ) (F : entireSeries) :
    PointLimit (fun t ↦ (transport B t y F).val) (verticalLimit h y F).val :=
  fun j z ↦ (vertical_limit h y F j).point le_rfl z

theorem dz_vertical (h : B.SmallTail) (y : ℝ) (F : entireSeries) :
    PointLimit (fun t ↦ dz (transport B t y F).val) (dz (verticalLimit h y F).val) := by
  intro j z
  simp only [coeff_dz]
  exact (vertical_limit h y F j).deriv le_rfl z

theorem verticalLimit_poisson (h : B.SmallTail) (y : ℝ) (F G : entireSeries) :
    verticalLimit h y (poissonBracket F G) =
      poissonBracket (verticalLimit h y F) (verticalLimit h y G) := by
  have e := point_vertical h y (poissonBracket F G)
  simp_rw [transport_poisson,poissonBracket_apply] at e
  apply Subtype.ext
  rw [poissonBracket_apply]
  exact e.unique ((PointLimit.const _).mul
    (((point_vertical h y F).euler.mul (dz_vertical h y G)).sub
      ((dz_vertical h y F).mul (point_vertical h y G).euler)))

theorem verticalLimit_scalar (h : B.SmallTail) (y : ℝ) (c : ℂ) :
    verticalLimit h y (algebraMap ℂ entireSeries c) = algebraMap ℂ entireSeries c := by
  have e := point_vertical h y (algebraMap ℂ entireSeries c)
  simp_rw [transport_scalar] at e
  exact Subtype.ext (e.unique (.const _))

/-- The algebra homomorphism obtained by taking the endpoint at infinite depth of vertical
transport. -/
def verticalHom (h : B.SmallTail) (y : ℝ) : entireSeries →ₐ[ℂ] entireSeries where
  toFun := verticalLimit h y
  map_zero' := by simpa using verticalLimit_scalar h y 0
  map_one' := by simpa using verticalLimit_scalar h y 1
  map_add' F G := by
    have e := point_vertical h y (F+G)
    simp_rw [transport_add,Subalgebra.coe_add] at e
    exact Subtype.ext (e.unique ((point_vertical h y F).add (point_vertical h y G)))
  map_mul' F G := by
    have e := point_vertical h y (F*G)
    simp_rw [transport_mul,Subalgebra.coe_mul] at e
    exact Subtype.ext (e.unique ((point_vertical h y F).mul (point_vertical h y G)))
  commutes' := verticalLimit_scalar h y

variable {d : Data} {h : Walls d} {H : ℂ → Walls d} {s : ℝ}

theorem gaussian_smallTail (hH : IsCompletion h H) (hs : Irrational s) :
    ((gaussianRectangle d hH).verticalPath s).SmallTail := by
  intro j R _ ε hε
  obtain ⟨T,hT⟩ := vertical_massBound hH hs R j hε
  exact eventually_atTop.mpr ⟨T,fun a ha b hb ↦ hT b a ha hb⟩

theorem TendsThrough.deckStep (d : Data) {X : ℝ → entireSeries} (hx : TendsThrough m X F) :
    TendsThrough m (fun t ↦ deckStepAlgHom d (X t)) (deckStepAlgHom d F) := by
  intro R hR ε hε
  have hc (j : Fin (m+1)) : Continuous (fun z ↦ d.factor (0,1) z ^ j.val) := by
    simp only [factor_step]
    fun_prop
  choose c hc' using fun j ↦ (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hc j).continuousOn
  obtain ⟨C,hC⟩ := Finite.exists_le c
  let D := max 1 C
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [hx (R+‖d.τ‖) (by positivity) (ε/D) (by positivity)] with t ht j hj z hz
  rw [← map_sub]
  change ‖coeff j (deckPull d (0,1) (X t - F).val) z‖ ≤ _
  rw [coeff_deckStep,norm_mul]
  let k : Fin (m+1) := ⟨j,by omega⟩
  have he : ‖d.factor (0,1) z ^ j‖ ≤ D :=
    (hc' k z (by simpa using hz)).trans ((hC k).trans (le_max_right _ _))
  exact (mul_le_mul he (ht j hj (z+d.τ) ((norm_add_le _ _).trans (by linarith)))
    (norm_nonneg _) hd.le).trans (le_of_eq (mul_div_cancel₀ _ hd.ne'))

/-- Vertical transport from the limiting end intertwines the limiting wall action with the period
operator at finite depth. -/
theorem period_limit (hH : IsCompletion h H) (hs : Irrational (s+1)) (y : ℝ)
    (horiz : TendsThrough m (fun t ↦ gaussianPeriod d hH s t F) G) :
    JetEq (m+1)
      (gaussianPeriod d hH s y (verticalLimit (gaussian_smallTail hH hs) y F)).val
      (verticalLimit (gaussian_smallTail hH hs) y G).val := by
  have e := vertical_limit_moving (gaussian_smallTail hH hs) y horiz
  simp_rw [← period_intertwine d hH s _ y F] at e
  apply TendsThrough.unique _ e
  apply TendsThrough.transport
  exact (vertical_limit (gaussian_smallTail hH hs) y F m).deckStep d

end FormalNeighborhoods
