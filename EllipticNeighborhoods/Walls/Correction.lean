module

public import EllipticNeighborhoods.Walls.DeckError
public import EllipticNeighborhoods.Walls.Truncation

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology ContDiff

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {S : Surface d}
  {m : ℕ} {z : ℂ}


variable {B : g.Chart → ChartMap} {i j : g.Chart} {w : ℂ}

namespace Normalization

variable {h : Walls d} {ss : List ℚ} {a : ℤ}


variable {B' : g.Chart → ChartMap} {μ : ℝ} {M M' : ℕ} {h' : Walls d} {ss' : List ℚ}

def SameBelow (B B' : g.Chart → ChartMap) (m : ℕ) :=
  ∀ (i : g.Chart) z, z ∈ i.U → AgreeBelow z m (B i).Z (B' i).Z

theorem SameBelow.refl (B : g.Chart → ChartMap) (m : ℕ) : SameBelow B B m :=
  fun _ _ _ _ _ ↦ rfl

theorem SameBelow.symm (e : SameBelow B B' m) : SameBelow B' B m :=
  fun i z hz k hk ↦ (e i z hz k hk).symm

theorem SameBelow.near (e : SameBelow B B' m) (i : g.Chart) (hi : z ∈ i.U) :
    ∀ k < m, coeff k (B i).Z =ᶠ[𝓝 z] coeff k (B' i).Z :=
  fun k hk ↦ (i.U.isOpen.eventually_mem hi).mono fun _ ht ↦ e i _ ht k hk

theorem SameBelow.fiber (e : SameBelow B B' m) (hΩ : Normalized g Ω)
    (b : Adapted g Ω B) (b' : Adapted g Ω B') (i : g.Chart) (hi : z ∈ i.U) :
    AgreeBelow z (m+1) (X * (B i).R) (X * (B' i).R) := by
  apply vertical_unique_below (ρ := density Ω i) (Z := (B i).Z) (W := (B' i).Z) (a := 0)
  filter_upwards [i.U.isOpen.mem_nhds hi] with w hw
  have he : coeff 0 (B i).Z =ᶠ[𝓝 w] id :=
    (i.U.isOpen.eventually_mem hw).mono fun _ ht ↦ b.Z0 i ht
  refine ⟨b.logPair i hw, b'.logPair i hw, density_zero hΩ i hw, ?_, ?_, ?_⟩
  · rw [coeff_dz, he.deriv_eq, deriv_id]
  · rw [b.T1 i hw, b'.T1 i hw]
  · simpa only [show C (fun _ : ℂ ↦ (0 : ℂ)) = (0 : Series) from map_zero C, add_zero]
      using e i w hw

theorem DeckBelow.change (hd : DeckBelow B h ss m) (hΩ : Normalized g Ω)
    (b : Adapted g Ω B) (b' : Adapted g Ω B') (e : SameBelow B B' m) (hm : 0 < m)
    (hh : EqBelow m (standardStep h ss base) (standardStep h' ss' base)) :
    DeckBelow B' h' ss' m := by
  intro i j a w hi hj k hk
  have ht : Overlap i j w (d.shift (a,1) w) := ⟨hi,hj,d.proj_shift _ _⟩
  have he := AgreeBelow.pull hm (e i w hi) ((e.fiber hΩ b b' i hi).mono (Nat.le_succ m))
    (standardStep h ss base)
  rw [← ht.transfer_below (e.near j hj) k hk, hd i j a w hi hj k hk, map_add, map_add,
    Pi.add_apply, Pi.add_apply, target, target, ChartMap.act, ChartMap.act, he k hk]
  exact congrArg (· + _) (coeff_pull_congr fun l hl ↦ (hh l (hl.trans_lt hk)).eventuallyEq)

theorem DeckBelow.trunc (hd : DeckBelow B h ss m) (hΩ : Normalized g Ω)
    (b : Adapted g Ω B) (hm : 0 < m) (hs : IsSlopeList d μ M ss)
    (hs' : IsSlopeList d μ M' ss') (hm₁ : m ≤ M + 1) (hm₂ : m ≤ M' + 1)
    (hh : ∀ l < m, h l = h' l) : DeckBelow B h' ss' m :=
  hd.change hΩ b b (SameBelow.refl B m) hm (standardStep_eqBelow_of_wall_eq hs hs' hm₁ hm₂ hh _)

def delta (B B' : g.Chart → ChartMap) (m : ℕ) (i : g.Chart) (z : ℂ) :=
  (coeff m (B i).Z z - coeff m (B' i).Z z) * conormal g i z ^ m

theorem delta_target (hΩ : Normalized g Ω) (b : Adapted g Ω B) (b' : Adapted g Ω B')
    (e : SameBelow B B' m) (hm : 0 < m) (h : Walls d) (ss : List ℚ) (hi : z ∈ i.U) :
    coeff m (target B h ss i) z - coeff m (target B' h ss i) z =
      coeff m (B i).Z z - coeff m (B' i).Z z := by
  have he : coeff 0 (standardStep h ss base) = fun w ↦ w + d.τ := by
    funext w
    rw [coeff_zero_standardStep, base, coeff_zero_C]
    rfl
  rw [target, target, ChartMap.act, ChartMap.act, coeff_pull_diff hm (e i z hi)
    (e.fiber hΩ b b' i hi) (by simp), he]
  simp

theorem delta_transfer (b : Adapted g Ω B) (b' : Adapted g Ω B')
    (e : SameBelow B B' m) (hi : z ∈ i.U) (hj : d.shift (a,1) z ∈ j.U) :
    (coeff m (i.transfer j (B j).Z) z - coeff m (i.transfer j (B' j).Z) z) *
        conormal g i z ^ m =
      d.factor (0,1) z ^ m * delta B B' m j (d.shift (a,1) z) := by
  have h : Overlap i j z (d.shift (a,1) z) := ⟨hi,hj,d.proj_shift _ _⟩
  have hf : d.factor (a,1) z = d.factor (0,1) z := by simp [Data.factor, TauCeti.thetaFactor_def]
  rw [h.leading (b.analytic_Z j hj) (b'.analytic_Z j hj) (e.near j hj), mul_assoc,
    ← mul_pow, change_jac_factor g i j (a,1) z hi hj, hf, mul_pow, delta]
  ring


def wallSum (d : Data) (m : ℕ) (u : Fin (d.n * m) → ℂ) (ss : List ℚ) (z : ℂ) :=
  ∑ s ∈ ss.toFinset, kappa⁻¹ * m * coeff m (wall (degreeWalls d m u) s) z

theorem wall_target (b : Adapted g Ω B) (hm : 0 < m) (h : Walls d) (hs : ss.Nodup)
    (u : Fin (d.n*m) → ℂ) (hi : z ∈ i.U) :
    (coeff m (target B (h + degreeWalls d m u) ss i) z - coeff m (target B h ss i) z) *
        conormal g i z ^ m = wallSum d m u ss z := by
  let F := standardStep (h + degreeWalls d m u) ss base
  let G := standardStep h ss base
  have he : EqBelow m F G := standardStep_degree_add_below h hm u ss entire_base (eqBelow_zero _ _)
  let Z := (B i).Z
  let T : Series := X * (B i).R
  let e := pullHom Z T z (by simp [T])
  let f : coeffsAnalytic (coeff 0 Z z) := ⟨F, fun k ↦ entire_standardStep _ _ entire_base k _⟩
  let g' : coeffsAnalytic (coeff 0 Z z) := ⟨G, fun k ↦ entire_standardStep _ _ entire_base k _⟩
  have hh : evaluate z (pull Z T (F - G)) =
      evaluate z (pull Z T F) - evaluate z (pull Z T G) := map_sub e f g'
  have hz : coeff 0 Z z = z := b.Z0 i hi
  have ht : coeff 1 T z = (conormal g i z)⁻¹ := b.T1 i hi
  have hc : coeff m F z = coeff m G z + wallSum d m u ss z :=
    standardStep_degree_add_base h hm u hs z
  have hv (l) (hl : l < m) : coeff l (F-G) =ᶠ[𝓝 (coeff 0 Z z)] 0 := by
    rw [map_sub, he l hl, sub_self]
  have ha := congrArg (coeff m) hh
  rw [map_sub, coeff_evaluate, coeff_evaluate, coeff_evaluate,
    coeff_pull_of_vanish (by simp [T]) _ hv, hz, ht, map_sub, Pi.sub_apply, hc,
    add_sub_cancel_left] at ha
  change (coeff m (pull Z T F) z - coeff m (pull Z T G) z) * _ = _
  rw [← ha, mul_assoc, ← mul_pow, inv_mul_cancel₀ (conormal_ne g i hi), one_pow, mul_one]

theorem error_change (hΩ : Normalized g Ω) (b : Adapted g Ω B) (b' : Adapted g Ω B')
    (e : SameBelow B B' m) (hm : 0 < m) (h : Walls d) (hs : ss.Nodup)
    (u : Fin (d.n*m) → ℂ) (hi : z ∈ i.U) (hj : d.shift (a,1) z ∈ j.U) :
    error B' (h + degreeWalls d m u) ss m i j z =
      error B h ss m i j z + delta B B' m i z -
        d.factor (0,1) z ^ m * delta B B' m j (d.shift (a,1) z) - wallSum d m u ss z := by
  rw [← delta_transfer b b' e hi hj, ← wall_target b' hm h hs u hi, error, error, delta,
    ← delta_target hΩ b b' e hm h ss hi]
  ring

theorem error_zero_iff (hd : DeckBelow B h ss m) (hm : 0 < m) :
    DeckBelow B h ss (m+1) ↔
      ∀ (i j : g.Chart) (a : ℤ) z, z ∈ i.U → d.shift (a,1) z ∈ j.U → error B h ss m i j z = 0 := by
  constructor
  · intro hn i j a w hi hj
    have e := hn i j a w hi hj m (Nat.lt_succ_self _)
    rw [map_add, coeff_C, ite_eq_right hm.ne', add_zero] at e
    rw [error, e, sub_self, zero_mul]
  · intro hz i j a w hi hj k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl | rfl
    · exact hd i j a w hi hj k hl
    have e := hz i j a w hi hj
    rw [error] at e
    rw [map_add, coeff_C, ite_eq_right hm.ne', add_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (pow_ne_zero _ (conormal_ne g i hi)))

theorem periodic_delta (b : Adapted g Ω B) (b' : Adapted g Ω B')
    (p : PeriodicBelow B (m+1)) (p' : PeriodicBelow B' (m+1))
    (e : SameBelow B B' m) (hm : 0 < m) :
    ∃ K : ℂ → ℂ, Differentiable ℂ K ∧ Function.Periodic K 1 ∧
      ∀ i : g.Chart, ∀ w ∈ i.U, K w = delta B B' m i w := by
  have he (i j : g.Chart) (a : ℤ) (w : ℂ) (hi : w ∈ i.U) (hj : w+a ∈ j.U) :
      delta B B' m i w = delta B B' m j (w+a) := by
    have t := Overlap.int i j a hi hj
    have ha := t.leading (b.analytic_Z j hj) (b'.analytic_Z j hj) (e.near j hj)
    rw [p.glue i j a w hi hj m (Nat.lt_succ_self _),
      p'.glue i j a w hi hj m (Nat.lt_succ_self _), map_add, map_add,
      coeff_C, ite_eq_right hm.ne', add_zero, add_zero] at ha
    rw [delta, delta, ha, mul_assoc, ← mul_pow, change_jac_int g i j a hi hj]
  choose I hI using patch_cover g.S
  let K := fun w ↦ delta B B' m (I w) w
  have hk (i : g.Chart) (w : ℂ) (hi : w ∈ i.U) : K w = delta B B' m i w := by
    simpa [K] using he (I w) i 0 w (hI w) (by simpa)
  refine ⟨K, ?_, ?_, hk⟩
  · intro w
    have ha : AnalyticAt ℂ (delta B B' m (I w)) w :=
      (((b.analytic_Z _ (hI w)) m).sub ((b'.analytic_Z _ (hI w)) m)).mul
        ((conormal_analytic g _ w (hI w)).pow m)
    exact ha.differentiableAt.congr_of_eventuallyEq (((I w).U.isOpen.eventually_mem
      (hI w)).mono (hk (I w)))
  · intro w
    simpa [K] using (he (I w) (I (w+1)) 1 w (hI w) (by simpa using hI (w+1))).symm

end Normalization
end EllipticNeighborhoods
