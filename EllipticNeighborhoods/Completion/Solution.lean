module

public import EllipticNeighborhoods.Completion.Anomaly
public import EllipticNeighborhoods.Theta.Product

/-! Construction of the solution for arbitrary wall data by recursion in height. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter
open scoped Topology ComplexConjugate

variable {d : Data}

private abbrev Row (h : Walls d) (m : ℕ) :=
  (k : Fin (d.n * m)) → {f : ℂ → ℂ // RegularBelow f ∧
    (∀ u : ℂ, 0 ≤ u.im → f u = 0) ∧ Tendsto f (comap Complex.im atBot) (𝓝 (h m k))}

private def lowerRows {h : Walls d} {m : ℕ} (prev : ∀ a < m, Row h a) (u : ℂ) : Walls d :=
  fun a j ↦ if ha : a < m then (prev a ha j).val u else 0

private theorem completion_step (h : Walls d) (m : ℕ) (prev : ∀ a < m, Row h a) :
    ∃ r : Row h m, ∀ k u, u.im < 0 →
      HasDerivAt (r k).val (anomaly d u (lowerRows prev u) m k) u := by
  have reg (a : ℕ) (ha : a < m) (j : Fin (d.n * a)) :
      RegularBelow (fun u ↦ lowerRows prev u a j) := by
    simp only [lowerRows, dite_eq_left ha]
    exact (prev a ha j).property.1
  choose F hd ht using fun k ↦ anomaly_primitive (productFormula d) reg k (h m k)
  let f := fun k (u : ℂ) ↦ if u.im < 0 then F k u else 0
  have der (k) (u : ℂ) (hu : u.im < 0) :
      HasDerivAt (f k) (anomaly d u (lowerRows prev u) m k) u := by
    apply (hd k u hu).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hu)] with z hz
    exact ite_eq_left hz
  have lim (k) : Tendsto (f k) (comap Complex.im atBot) (𝓝 (h m k)) := by
    refine (ht k).congr' ?_
    filter_upwards [tendsto_comap.eventually (eventually_lt_atBot (0 : ℝ))] with z hz
    exact (ite_eq_left hz).symm
  exact ⟨fun k ↦ ⟨f k, RegularBelow.of_limit _ (fun u hu ↦ (der k u hu).differentiableAt)
    (lim k), fun _ hu ↦ ite_eq_right (not_lt.mpr hu), lim k⟩, der⟩

theorem existsUnique_solution (h : Walls d) : ∃! H, IsCompletion h H := by
  let next := fun m prev ↦ (completion_step h m prev).choose
  let r := Nat.lt_wfRel.wf.fix (C := Row h) next
  let H : ℂ → Walls d := fun u m k ↦ (r m k).val u
  have sol : IsCompletion h H := by
    refine ⟨fun u hu ↦ funext fun m ↦ funext fun k ↦ (r m k).property.2.1 u hu,
      fun m k u hu ↦ ?_, fun m k ↦ (r m k).property.2.2⟩
    let prev : ∀ a < m, Row h a := fun a _ ↦ r a
    have low (a : ℕ) (ha : a < m) : H u a = lowerRows prev u a := by
      funext j
      simp only [lowerRows, dite_eq_left ha, H, prev]
    rw [anomaly_congr_below u k low]
    change HasDerivAt (r m k).val _ u
    have e : r m = next m prev := Nat.lt_wfRel.wf.fix_eq (C := Row h) next m
    rw [e]
    exact (completion_step h m prev).choose_spec k u hu
  exact ⟨H, sol, fun _ hg ↦ hg.unique sol⟩

def completion (h : Walls d) : ℂ → Walls d := (existsUnique_solution h).choose

theorem completion_spec (h : Walls d) : IsCompletion h (completion h) :=
  (existsUnique_solution h).choose_spec.1

theorem completion_zero (d : Data) : completion (d := d) 0 = 0 :=
  (completion_spec _).unique (isCompletion_zero d)

theorem hasFormula_iff (A : Series) (h : Walls d) :
    HasFormula A h ↔ A = thetaPotential (completion h (conj d.τ)) := by
  constructor
  · rintro ⟨H, hH, _, rfl⟩
    rw [hH.unique (completion_spec h)]
  · exact fun he ↦ ⟨completion h, completion_spec h, fun _ hF ↦ hF.unique (completion_spec h), he⟩

theorem vertical_deriv {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    (m : ℕ) (k : Fin (d.n * m)) (x β : ℝ) (hβ : 0 < β) :
    let u : ℝ → ℂ := fun t ↦ x - (t : ℂ) * Complex.I
    HasDerivAt (fun t ↦ H (u t) m k)
      (-Complex.I * anomaly d (u β) (H (u β)) m k) β := by
  intro u
  have h : HasDerivAt u (-Complex.I) β := by
    have hd : HasDerivAt (fun z : ℂ ↦ (x : ℂ) - z * Complex.I) (-Complex.I) (β : ℂ) := by
      simpa using (((hasDerivAt_id' (β : ℂ)).mul_const Complex.I).const_sub (x : ℂ))
    exact hd.comp_ofReal
  have hu : (u β).im < 0 := by simp [u, hβ]
  exact (hH.equation m k _ hu).scomp β h

end EllipticNeighborhoods
