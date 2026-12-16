module

public import FormalNeighborhoods.Polar.Wall.Difference
public import FormalNeighborhoods.Polar.Deck.Difference
public import FormalNeighborhoods.Polar.FiniteLift

/-!
# Splitting a deck discrepancy into a wall and a correction

A periodic discrepancy in one height has a theta-theoretic wall component and a solution of the associated deck difference equation. Period functionals recover the wall component.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries

variable {d : Data} {μ : ℝ} {m : ℕ}

/-- The sum of the degree-`m` coefficients of the wall terms in the given slope list. -/
def wallDegree (h : Walls d) (m : ℕ) (ss : List ℚ) (z : ℂ) : ℂ :=
  (ss.map fun s ↦ coeff m (wall h s) z).sum

theorem wallDegree_sameRow {h k : Walls d} (he : h m = k m) (ss : List ℚ) :
    wallDegree h m ss = wallDegree k m ss := by
  funext z
  unfold wallDegree
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  simp only [wall, coeff_mk, Walls.entry, he]

theorem wallDegree_zero (d : Data) (m : ℕ) (ss : List ℚ) : wallDegree (0 : Walls d) m ss = 0 := by
  have h (s : ℚ) (z : ℂ) : coeff m (wall (0 : Walls d) s) z = 0 := by
    simp only [wall, coeff_mk]
    split_ifs
    · simp [Walls.entry]
    · rfl
  funext z
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change coeff m (wall (0 : Walls d) s) z + wallDegree (0 : Walls d) m ss z = 0
    simp only [h, ih, Pi.zero_apply, zero_add]

theorem wallDegree_differentiable (h : Walls d) (m : ℕ) (ss : List ℚ) :
    Differentiable ℂ (wallDegree h m ss) := by
  induction ss with
  | nil => exact differentiable_const _
  | cons s ss ih => exact (fun z ↦ (entire_wall h s m z).differentiableAt.add (ih z))

theorem wallDegree_periodic (h : Walls d) (m : ℕ) (ss : List ℚ) :
    Function.Periodic (wallDegree h m ss) 1 := by
  induction ss with
  | nil => intro z; rfl
  | cons s ss ih =>
    intro z
    change coeff m (wall h s) (z + 1) + wallDegree h m ss (z + 1) = _
    rw [periodic_wall h s m z, ih z]
    rfl

theorem wallDegree_pairing (h : Walls d) (hm : 0 < m) {ss : List ℚ}
    (hs : IsSlopeList d μ m ss) (f : ThetaPiece d m) :
    (∫ x : ℝ in 0..1, wallDegree h m ss x * f.val x) = wallValue h m f := by
  have hfc := (TauCeti.mem_thetaSections_iff.mp f.property).1.continuous.comp Complex.continuous_ofReal
  simp only [wallDegree, ← List.sum_map_mul_right]
  rw [integral_list_map ss (fun s t ↦ coeff m (wall h s) t * f.val t)
    (fun s ↦ (((entire_wall h s).continuous m).comp Complex.continuous_ofReal).mul hfc)]
  exact sum_wall_top_integral h hm hs f

/-- The linear functional on theta sections obtained by period integration against a continuous
forcing term. -/
def periodFunctional (R : ℂ → ℂ) (hR : Continuous R) : Module.Dual ℂ (ThetaPiece d m) where
  toFun f := ∫ x : ℝ in 0..1, R (x : ℂ) * f.val x
  map_add' f g := by
    change (∫ x : ℝ in 0..1, R (x : ℂ) * (f.val x + g.val x)) = _
    have hfc := (TauCeti.mem_thetaSections_iff.mp f.property).1.continuous.comp Complex.continuous_ofReal
    have hgc := (TauCeti.mem_thetaSections_iff.mp g.property).1.continuous.comp Complex.continuous_ofReal
    simp only [mul_add]
    exact intervalIntegral.integral_add
      (((hR.comp Complex.continuous_ofReal).mul hfc).intervalIntegrable 0 1)
      (((hR.comp Complex.continuous_ofReal).mul hgc).intervalIntegrable 0 1)
  map_smul' a f := by
    change (∫ x : ℝ in 0..1, R (x : ℂ) * (a * f.val x)) = a * _
    simp only [mul_left_comm _ a, intervalIntegral.integral_const_mul]

/-- The Gaussian factor normalizing the Fourier mode of a theta section at a wall index. -/
def wallGaussian (d : Data) (m : ℕ) (j : Fin (d.n*m)) : ℂ :=
  Complex.exp (kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * m))

theorem intervalIntegrable_theta_mul (R : ℂ → ℂ) (hR : Continuous R)
    (f : ThetaPiece d m) : IntervalIntegrable (fun x : ℝ ↦ R (x : ℂ) * f.val x)
      MeasureTheory.volume 0 1 :=
  ((hR.comp Complex.continuous_ofReal).mul
    ((TauCeti.mem_thetaSections_iff.mp f.property).1.continuous.comp Complex.continuous_ofReal)).intervalIntegrable 0 1

theorem wallValue_single (hm : 0 < m) (r : Fin (d.n*m) → ℂ) (j : Fin (d.n*m)) :
    wallValue (d := d) (Pi.single m r) m
      (TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0 j) = r j / wallGaussian d m j := by
  classical
  rw [wallValue, LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp [Module.Basis.coord_apply, wallGaussian]
  · intro i _ hne
    simp [Module.Basis.coord_apply, hne]
  · simp

private theorem exists_wallValue (hm : 0 < m) (ℓ : Module.Dual ℂ (ThetaPiece d m)) :
    ∃ r : Fin (d.n*m) → ℂ, wallValue (d := d) (Pi.single m r) m = ℓ := by
  let B := TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0
  let r (j : Fin (d.n*m)) := ℓ (B j) * wallGaussian d m j
  refine ⟨r, B.ext fun j ↦ ?_⟩
  rw [wallValue_single hm]
  dsimp only [r, wallGaussian]
  rw [mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

/-- Separate a periodic entire function into the wall modes at the cut and a deck coboundary. -/
theorem wall_degree_split (hm : 0 < m) {ss : List ℚ} (hs : IsSlopeList d μ m ss)
    {R : ℂ → ℂ} (eR : Differentiable ℂ R) (pR : Function.Periodic R 1) :
    ∃! q : (Fin (d.n*m) → ℂ) × (ℂ → ℂ),
      Differentiable ℂ q.2 ∧ Function.Periodic q.2 1 ∧
        ∀ z, R z + q.2 z - d.factor (0, 1) z ^ m * q.2 (z + d.τ) =
          wallDegree (Pi.single m q.1) m ss z := by
  let ℓ := periodFunctional (d := d) (m := m) R eR.continuous
  obtain ⟨r, hr⟩ := exists_wallValue hm ℓ
  let W := wallDegree (d := d) (Pi.single m r) m ss
  have eW : Differentiable ℂ W := wallDegree_differentiable _ _ _
  have pW : Function.Periodic W 1 := wallDegree_periodic _ _ _
  have hOrth (f : ThetaPiece d m) : (∫ x : ℝ in 0..1, (W - R) x * f.val x) = 0 := by
    simp only [Pi.sub_apply, sub_mul]
    rw [intervalIntegral.integral_sub (intervalIntegrable_theta_mul W eW.continuous f)
      (intervalIntegrable_theta_mul R eR.continuous f)]
    exact sub_eq_zero.mpr ((wallDegree_pairing _ hm hs f).trans (LinearMap.congr_fun hr f))
  obtain ⟨K, eK, pK, hK⟩ := (negativeDeck_solvable_iff d hm (eW.sub eR) (pW.sub pR)).mpr hOrth
  refine ⟨⟨r,K⟩, ⟨eK, pK, fun z ↦ by have h := hK z; change _ = W z - R z at h; linear_combination h⟩, ?_⟩
  rintro ⟨r', K'⟩ ⟨eK', pK', he'⟩
  let W' := wallDegree (d := d) (Pi.single m r') m ss
  have eW' : Differentiable ℂ W' := wallDegree_differentiable _ _ _
  have pW' : Function.Periodic W' 1 := wallDegree_periodic _ _ _
  have he (z : ℂ) : (K' - K) z - d.factor (0, 1) z ^ m * (K' - K) (z + d.τ) = (W' - W) z := by
    have h' := he' z
    change R z + K' z - d.factor (0,1) z ^ m * K' (z + d.τ) = W' z at h'
    have h := hK z
    change K z - d.factor (0,1) z ^ m * K (z + d.τ) = W z - R z at h
    simp only [Pi.sub_apply]
    linear_combination h' - h
  have hTest := (negativeDeck_solvable_iff d hm (eW'.sub eW) (pW'.sub pW)).mp
    ⟨K'-K, eK'.sub eK, pK'.sub pK, he⟩
  have hrr : r' = r := by
    funext j
    let f := TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0 j
    have h := hTest f
    simp only [Pi.sub_apply, sub_mul] at h
    rw [intervalIntegral.integral_sub (intervalIntegrable_theta_mul W' eW'.continuous f)
      (intervalIntegrable_theta_mul W eW.continuous f)] at h
    have hu := sub_eq_zero.mp h
    change (∫ x : ℝ in 0..1, wallDegree (Pi.single m r') m ss x * f.val x) =
      (∫ x : ℝ in 0..1, wallDegree (Pi.single m r) m ss x * f.val x) at hu
    rw [wallDegree_pairing _ hm hs, wallDegree_pairing _ hm hs,
      wallValue_single hm r' j, wallValue_single hm r j] at hu
    exact (div_left_inj₀ (Complex.exp_ne_zero _)).mp hu
  refine Prod.ext hrr ?_
  have hZ := negative_theta_zero (d := d) (f := K' - K) hm (eK'.sub eK) (pK'.sub pK) (fun z ↦ by
    apply sub_eq_zero.mp
    rw [he z]
    simp [W', W, hrr])
  exact sub_eq_zero.mp hZ

end FormalNeighborhoods
