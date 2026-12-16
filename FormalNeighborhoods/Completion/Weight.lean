module

public import FormalNeighborhoods.Completion.Variation

/-! Equivariance for the weight action and its differential. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

variable {d : Data} {ι : ℕ → Type*}

/-- Scale each row by the scalar raised to the index of the row. -/
def Walls.scaleRows (c : ℂ) (h : (m : ℕ) → ι m → ℂ) : (m : ℕ) → ι m → ℂ :=
  fun m j ↦ c ^ m * h m j

@[simp] theorem Walls.scaleRows_apply (c : ℂ) (h : (m : ℕ) → ι m → ℂ) (m : ℕ) (j : ι m) :
    Walls.scaleRows c h m j = c ^ m * h m j := rfl

theorem Walls.scaleRows_scaleRows (a b : ℂ) (h : (m : ℕ) → ι m → ℂ) :
    Walls.scaleRows a (Walls.scaleRows b h) = Walls.scaleRows (a*b) h := by
  funext m j
  simp only [Walls.scaleRows_apply, mul_pow, mul_assoc]

@[simp] theorem Walls.scaleRows_one (h : (m : ℕ) → ι m → ℂ) : Walls.scaleRows 1 h = h := by
  funext m j
  simp

/-- Scale each wall row by the scalar raised to its transverse degree. -/
def Walls.scale (c : ℂ) (h : Walls d) : Walls d := Walls.scaleRows c h

/-- The infinitesimal weighted scaling operator, multiplying a row by its transverse degree. -/
def Walls.weight (h : Walls d) : Walls d := fun m j ↦ (m : ℂ) * h m j

theorem anomaly_scale (c u : ℂ) (h : Walls d) (m : ℕ) (k : Fin (d.n * m)) :
    anomaly d u (Walls.scale c h) m k = c ^ m * anomaly d u h m k := by
  unfold anomaly
  split
  · simp only [Walls.scale, Walls.scaleRows_apply]
    rw [mul_left_comm (c ^ m)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_left_comm (c ^ m)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have e : c ^ m = c ^ a.val * c ^ (m - a.val) := by
      rw [← pow_add, Nat.add_sub_of_le a.isLt.le]
    rw [e]
    ring
  · rw [mul_zero]

/-- Completion commutes with weighted scaling in the transverse degrees. -/
theorem completion_scale (c : ℂ) (h : Walls d) (u : ℂ) :
    completion (Walls.scale c h) u = Walls.scale c (completion h u) := by
  have H := completion_spec h
  have hg : IsCompletion (Walls.scale c h) (fun v ↦ Walls.scale c (completion h v)) := by
    constructor
    · intro v hv
      funext m j
      simp [H.outside v hv, Walls.scale]
    · intro m k v hv
      rw [anomaly_scale]
      exact (H.equation m k v hv).const_mul _
    · intro m k
      exact (H.initial m k).const_mul _
  exact congrFun ((completion_spec _).unique hg) u

theorem HasVariation.curve {f : Walls d → ℂ} (hf : HasVariation f)
    {h ξ : Walls d} {y : ℂ} (hl : HasDerivAt (fun t : ℂ ↦ f (h + t • ξ)) y 0)
    (γ : ℂ → Walls d) (he : γ 0 = h)
    (hd : ∀ m k, HasDerivAt (fun t ↦ γ t m k) (ξ m k) 0) :
    HasDerivAt (fun t ↦ f (γ t)) y 0 := by
  obtain ⟨l, hL⟩ := hf h
  have hline (m) (k) :
      HasDerivAt (fun t : ℂ ↦ (h + t • ξ) m k) (ξ m k) 0 := by
    have H := ((hasDerivAt_id' (0 : ℂ)).mul_const (ξ m k)).const_add (h m k)
    rw [one_mul] at H
    exact H
  rw [hl.unique (hL (fun t ↦ h + t • ξ) ξ (by simp) hline)]
  exact hL γ ξ he hd

theorem scale_deriv (h : Walls d) (m : ℕ) (j : Fin (d.n * m)) :
    HasDerivAt (fun t : ℂ ↦ Walls.scale (1 + t) h m j) (Walls.weight h m j) 0 := by
  have H := (((hasDerivAt_id' (0 : ℂ)).const_add 1).pow m).mul_const (h m j)
  simp only [add_zero, one_pow, mul_one] at H
  exact H

theorem completion_variation_weight (h : Walls d) (u : ℂ) (J : Walls d →ₗ[ℂ] Walls d)
    (hd : ∀ ξ : Walls d, ∀ m k, HasDerivAt (fun t : ℂ ↦ completion (h + t • ξ) u m k)
      (J ξ m k) 0) : J (Walls.weight h) = Walls.weight (completion h u) := by
  funext m j
  have he : Walls.scale (1 + 0) h = h := by funext a k; simp [Walls.scale]
  have H := ((separated_completion m j).variation u).curve (hd (Walls.weight h) m j)
    (fun t ↦ Walls.scale (1 + t) h) he (scale_deriv h)
  simp only [completion_scale] at H
  exact H.unique (scale_deriv _ _ _)

end FormalNeighborhoods
