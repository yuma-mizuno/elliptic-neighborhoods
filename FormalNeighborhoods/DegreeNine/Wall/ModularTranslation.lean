module

public import FormalNeighborhoods.DegreeNine.Consequences

/-!
# Translation of the elliptic period in the wall coordinates

Increasing the period by one multiplies each wall coordinate by its theta
phase. The corresponding diagonal action on reduced components is removed
by untwisting to a width-one periodic function.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods Function PowerSeries

/-- The quadratic phase of the wall coordinate `(j, p)` under translation of the lattice
marking. -/
def wallTPhase (j : ℕ) (p : ℤ) : ℂ := (p : ℂ)^2/(18*j)-(p : ℂ)/2

/-- The multiplier of each wall coordinate under a change of marking by T. -/
def wallTRows (w : Walls) : Walls := fun j p ↦ Complex.exp (κ*wallTPhase j p.val) * w j p

private theorem wallTPhase_period (j : ℕ) (hj : 0 < j) (p l : ℤ) :
    Complex.exp (κ*wallTPhase j (p+l*(9*(j : ℤ)))) = Complex.exp (κ*wallTPhase j p) := by
  have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨l*p+9*(j : ℤ)*(l*(l-1)/2),?_⟩
  have hEven : 2 ∣ l*(l-1) := by
    rcases Int.even_or_odd l with ⟨k,hk⟩ | ⟨k,hk⟩
    · refine ⟨k*(l-1),?_⟩
      linear_combination (l-1)*hk
    · refine ⟨l*k,?_⟩
      linear_combination l*hk
  have he := Int.ediv_mul_cancel hEven
  have hec := congrArg (fun x : ℤ ↦ (x : ℂ)) he
  push_cast at hec
  have hec' : ((l*(l-1)/2 : ℤ) : ℂ) = (l : ℂ)*((l : ℂ)-1)/2 := (eq_div_iff (by norm_num)).mpr hec
  simp only [wallTPhase,κ]
  push_cast
  rw [hec']
  field_simp
  ring

private theorem atIndex_wallTRows (w : Walls) (j : ℕ) (p : ℤ) :
    atIndex (wallTRows w j) p = Complex.exp (κ*wallTPhase j p) * atIndex (w j) p := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [atIndex]
  · have hn : (9*j : ℕ) ≠ 0 := by omega
    let _ : NeZero (9*j) := ⟨hn⟩
    let i := (ZMod.finEquiv (9*j)).symm (p : ZMod (9*j))
    have hmod : (i.val : ℤ) = p % ((9*j : ℕ) : ℤ) := by
      rw [show i.val = (p : ZMod (9*j)).val from finEquiv_symm_val _, ZMod.val_intCast]
    have hd : (i.val : ℤ) + (p / ((9*j : ℕ) : ℤ)) * (9*(j : ℤ)) = p := by
      rw [hmod, show 9*(j : ℤ) = ((9*j : ℕ) : ℤ) by push_cast; rfl, Int.emod_add_ediv_mul]
    have he := wallTPhase_period j hj i.val (p / ((9*j : ℕ) : ℤ))
    rw [hd] at he
    simp only [atIndex, dite_eq_right hn, wallTRows]
    rw [he]

private theorem wall_T_compare (τ : ℂ) (w : Walls) (s : ℚ) :
    wall (τ+1) (wallTRows w) s = shiftSeries (1/2) (wall τ w s) := by
  apply PowerSeries.ext
  intro j
  funext z
  simp only [coeff_shiftSeries, wall, coeff_mk]
  split_ifs with h
  · have hj : (j : ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
    rw [atIndex_wallTRows]
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [mul_comm (Complex.exp (κ*wallTPhase j _)), mul_assoc, ← Complex.exp_add]
    congr 2
    unfold κ wallTPhase
    field_simp
    ring
  · rfl

private theorem thetaFactor_T_compare (τ z : ℂ) (a : ℕ) :
    TauCeti.thetaFactor (9*(a : ℤ)) (τ+1) 0 0 0 1 z =
      TauCeti.thetaFactor (9*(a : ℤ)) τ 0 0 0 1 (z+1/2) := by
  rw [TauCeti.thetaFactor_zero_one, TauCeti.thetaFactor_zero_one]
  congr 1
  push_cast
  ring

private theorem step_T_compare (τ : ℂ) (w : Walls) (a M : ℕ) {U : Series} (hU : Regular U) :
    step (τ+1) (wallTRows w) a M (shiftSeries (1/2) U) =
      shiftSeries (1/2) (step τ w a M U) := by
  let deck (t : ℂ) (P : Series) := PowerSeries.mk fun j z ↦
    let θ := TauCeti.thetaFactor 9 t 0 0 0 1 z
    θ ^ j * θ⁻¹ ^ a * coeff j P (z + t)
  have hdeck : deck (τ+1) (shiftSeries (1/2) U) = shiftSeries (1/2) (deck τ U) := by
    apply PowerSeries.ext
    intro j
    funext z
    simp only [deck, coeff_mk, coeff_shiftSeries]
    have hFactor : TauCeti.thetaFactor 9 (τ+1) 0 0 0 1 z =
        TauCeti.thetaFactor 9 τ 0 0 0 1 (z+1/2) := by simpa using thetaFactor_T_compare τ z 1
    rw [hFactor]
    have hP := (hU j).2 (z+1/2+τ)
    rw [show z+(τ+1)+1/2 = z+1/2+τ+1 by ring, hP]
  change (slopes M).foldr _ (deck (τ+1) (shiftSeries (1/2) U)) =
    shiftSeries (1/2) ((slopes M).foldr _ (deck τ U))
  rw [hdeck]
  exact List.foldr_hom (shiftSeries (1/2)) fun s P ↦ by
    rw [wall_T_compare, flow_shift]

private theorem pull_T_section (τ : ℂ) {a : ℕ} (f : Sections (τ+1) a) :
    (fun z ↦ f.val (z-1/2)) ∈ Sections τ a := by
  obtain ⟨hd,h₁,hτ⟩ := TauCeti.mem_thetaSections_iff.mp f.property
  refine TauCeti.mem_thetaSections_iff.mpr ⟨hd.comp (by fun_prop),fun z ↦ ?_,fun z ↦ ?_⟩
  · rw [show z+1-1/2 = z-1/2+1 by ring,h₁]
  · have hPer : ∀ x : ℂ, f.val (x+1) = f.val x := by simpa using h₁
    rw [show z+τ-1/2 = z-1/2+τ by ring, ← hPer (z-1/2+τ), add_assoc, hτ]
    congr 1
    ring

private theorem lifts_wallTRows {τ : ℂ} {w : Walls} (h : Lifts τ w) : Lifts (τ+1) (wallTRows w) := by
  intro a ha f
  let f' : Sections τ a := ⟨fun z ↦ f.val (z-1/2),pull_T_section τ f⟩
  obtain ⟨U,hU,hUf⟩ := h a ha f'
  refine ⟨shiftSeries (1/2) U, ⟨?_,fun M ↦ ?_⟩,?_⟩
  · intro j
    have hc : coeff j (shiftSeries (1/2) U) = fun z ↦ coeff j U (z+1/2) :=
      funext (coeff_shiftSeries (1/2) U j)
    rw [hc]
    exact ⟨(hU.1 j).1.comp (by fun_prop),fun z ↦ by
      change coeff j U (z+1+1/2) = coeff j U (z+1/2)
      rw [add_right_comm z 1 (1/2), (hU.1 j).2]⟩
  · rw [InvariantThrough, step_T_compare τ w a M hU.1]
    apply PowerSeries.jet_eq_jet_iff.mpr
    intro j hj
    simp only [coeff_map, PowerSeries.jet_eq_jet_iff.mp (hU.2 M) j hj]
  · funext z
    rw [coeff_shiftSeries,hUf]
    change f.val (z+1/2-1/2) = f.val z
    rw [add_sub_cancel_right]

private theorem wallTPhase_reduced {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Complex.exp (κ * wallTPhase m (3*(k : ℤ))) = Periodic.qParam 1 (phase m k : ℂ) := by
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Periodic.qParam, Complex.ofReal_one, div_one, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(k : ℤ),?_⟩
  simp only [wallTPhase,phase,κ]
  push_cast
  field_simp
  ring

/-- Translation of the lattice marking multiplies each wall coordinate by its prescribed phase. -/
theorem wallT (τ : ℂ) (hτ : 0 < τ.im) : walls (τ+1) = wallTRows (walls τ) := by
  have hτ' : 0 < (τ+1).im := by simpa using hτ
  obtain ⟨hw,hL,-⟩ := reconstruction τ hτ
  have hSeed : wallTRows (walls τ) 1 = seed := by
    funext p
    change Complex.exp (κ*wallTPhase 1 p.val)*walls τ 1 p = seed p
    rw [hw.1, seed]
    by_cases hp : 3 ∣ p.val
    · obtain ⟨k,hk⟩ := hp
      have hK : k < 3 := by have := p.isLt; omega
      rw [ite_eq_left ⟨k,hk⟩,hk]
      push_cast
      rw [wallTPhase_reduced (by decide : 0 < 1)]
      rcases k with _ | _ | _ | k
      · simp [phase,Periodic.qParam]
      · simp [phase,Periodic.qParam]
      · rw [show (phase 1 2 : ℂ) = (1 : ℂ) by norm_num [phase]]
        simp [Periodic.qParam]
      · omega
    · rw [ite_eq_right hp,mul_zero]
  have hS : Solves (τ+1) hτ' (wallTRows (walls τ)) :=
    ⟨hSeed,(lifts_iff _ hτ' _).mp (lifts_wallTRows hL)⟩
  exact solves_eq_of_brackets_span (bracketsSpan _ hτ') (reconstruction _ hτ').1 hS

/-- Translation of the lattice marking acts on the reduced holomorphic row by its diagonal phase
matrix. -/
theorem g_translate (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) : g (τ+1) m = T (g τ m) := by
  funext k
  unfold g T
  rw [wallT τ hτ, atIndex_wallTRows, wallTPhase_reduced (Nat.zero_lt_of_lt k.isLt)]

/-- Removing the diagonal phase gives period one in the lattice parameter. -/
theorem periodic_untwist (m : ℕ) (k : Fin m) :
    Periodic (untwist k ∘ UpperHalfPlane.ofComplex) 1 :=
  periodic_untwist_of_g_translate k fun τ hτ ↦ g_translate τ hτ m

end DegreeNine
