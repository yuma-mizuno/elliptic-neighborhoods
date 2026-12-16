module

public import FormalNeighborhoods.Harmonic.Hamilton.Gaussian.Limit
public import FormalNeighborhoods.Harmonic.Hamilton.Strict.Basic

/-! The limiting transport from the standard coordinates, in the additive variable. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set
open scoped Topology ContDiff ComplexConjugate

variable {d : Data} {h : Walls d} {H : ℂ → Walls d} {b : ℝ} {m : ℕ}

theorem exp_kappa_int_add (z : ℂ) (a : ℤ) :
    Complex.exp (kappa * (z + a)) = Complex.exp (kappa * z) := by
  rw [mul_add, Complex.exp_add, mul_comm kappa (a : ℂ), Complex.exp_intCast_mul,
    show Complex.exp kappa = 1 from Complex.exp_two_pi_mul_I, one_zpow, mul_one]

theorem JetEq.transport {F G : entireSeries} (hf : JetEq m F.val G.val)
    (B : HamiltonPath) (a t : ℝ) :
    JetEq m (FormalNeighborhoods.transport B a t F).val (FormalNeighborhoods.transport B a t G).val := by
  have hd : JetEq m (F-G).val 0 := by
    intro j hj
    rw [Subalgebra.coe_sub,map_sub,hf j hj,sub_self,map_zero]
  have e := ((transport_order B a t (F-G) hd).mono (Nat.le_succ m)).trans hd
  intro j hj
  simpa only [← transportAlgEquiv_apply,map_sub,Subalgebra.coe_sub,map_zero,sub_eq_zero]
    using e j hj

/-- The transport from the limiting vertical chart at an irrational cut, followed by horizontal
transport at the specified depth. -/
def standardTransport (hH : IsCompletion h H) (hs : Irrational b) (y s : ℝ) :
    entireSeries →ₐ[ℂ] entireSeries :=
  (transportAlgEquiv ((gaussianRectangle d hH).horizontalPath y) b s).toAlgHom.comp
    (verticalHom (gaussian_smallTail hH hs) y)

theorem standardTransport_apply (hH : IsCompletion h H) (hs : Irrational b)
    (y s : ℝ) (F : entireSeries) :
    standardTransport hH hs y s F =
      transport ((gaussianRectangle d hH).horizontalPath y) b s
        (verticalLimit (gaussian_smallTail hH hs) y F) :=
  transportAlgEquiv_apply _ _ _ _

theorem standardTransport_order (hH : IsCompletion h H) (hs : Irrational b)
    (y s : ℝ) (F : entireSeries) (hf : JetEq m F.val 0) :
    JetEq (m+1) (standardTransport hH hs y s F).val F.val := by
  rw [standardTransport_apply]
  have he := verticalLimit_order (gaussian_smallTail hH hs) y F hf
  exact (transport_order _ _ _ _ ((he.mono (Nat.le_succ m)).trans hf)).trans he

theorem standardTransport_deck (hH : IsCompletion h H) (hs : Irrational b)
    (y s : ℝ) {ss : List ℚ} (hss : IsSlopeList d (-b*d.n) m ss) (F : entireSeries) :
    JetEq (m+1) (deckPull d (0,1) (standardTransport hH hs y (s+1) F).val)
      (standardTransport hH hs y s (hamiltonStepAlgHom h ss F)).val := by
  let B := (gaussianRectangle d hH).horizontalPath y
  let V := verticalLimit (gaussian_smallTail hH hs) y
  have e := (gaussian_conjugacy hH (horizontalApproximation hH) hs hss y F).transport B b s
  change JetEq _ (transport B b s (transport B (b-1) (b-1+1) (deckStepAlgHom d (V F)))).val _ at e
  rw [sub_add_cancel,transport_trans] at e
  rw [standardTransport_apply,standardTransport_apply]
  have ht := transport_deckStep d B B (b-1) s 1 (fun t ↦ deck_gaussianHorizontal d H t y) (V F)
  rw [sub_add_cancel] at ht
  change JetEq _ (deckStepAlgHom d (transport B b (s+1) (V F))).val _
  rw [ht]
  exact e

theorem transport_deck_int (d : Data) (k : ℤ) (B : HamiltonPath)
    (hb : ∀ s, deckPull d (k,0) (B.field s) = B.field s)
    (a t : ℝ) (F G : entireSeries) (he : deckPull d (k,0) F.val = G.val) :
    deckPull d (k,0) (transport B a t F).val = (transport B a t G).val := by
  have hsol : SolvesTransport B a G.val (fun r ↦ deckPull d (k,0) (transport B a r F).val) := by
    refine ⟨by rwa [transport_refl],fun m s z ↦ ?_⟩
    rw [← hb s,← deckPull_int_bracket]
    simp only [coeff_deckPull_int]
    exact (transport_solves B a F).equation m s (z+k)
  exact congrFun (transport_unique hsol (transport_solves B a G)) t

theorem standardTransport_int (hH : IsCompletion h H) (hs : Irrational b)
    (y s : ℝ) (k : ℤ) (F G : entireSeries) (he : deckPull d (k,0) F.val = G.val) :
    deckPull d (k,0) (standardTransport hH hs y s F).val = (standardTransport hH hs y s G).val := by
  rw [standardTransport_apply, standardTransport_apply]
  have hx (z : ℂ) : exponentialBase (z+k) = exponentialBase z := exp_kappa_int_add z k
  apply transport_deck_int
  · intro r
    change deckPull d (k,0) (gaussianHorizontal d H (r,y)) = _
    ext j z
    simp only [HamiltonRectangle.horizontalPath,gaussianRectangle,coeff_deckPull_int,gaussianHorizontal,
      coeff_C_mul,Pi.mul_apply,coeff_rectangleA,hx]
  · have hv (r : ℝ) : deckPull d (k,0) (gaussianVertical d H (b,r)) =
        gaussianVertical d H (b,r) := by
      ext j z
      simp only [coeff_deckPull_int,gaussianVertical,coeff_C_mul,Pi.mul_apply,coeff_rectangleU,hx]
    ext j z
    rw [coeff_deckPull_int]
    have h1 := point_vertical (gaussian_smallTail hH hs) y F j (z+k)
    have h2 := point_vertical (gaussian_smallTail hH hs) y G j z
    apply tendsto_nhds_unique _ h2
    refine h1.congr' (Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [← transport_deck_int d k ((gaussianRectangle d hH).verticalPath b) hv r y F G he,
      coeff_deckPull_int]

end FormalNeighborhoods
