module

public import EllipticNeighborhoods.Projection.Poles
public import EllipticNeighborhoods.Walls.Uniqueness

/-! Local triangular inversion and uniqueness of the analytic standard expansion. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter TopologicalSpace Series
open scoped Topology Manifold ContDiff ComplexConjugate

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S}

theorem entire_onLog {F : Series} (hF : hol {0}ᶜ F) :
    Entire (onLog F) := by
  intro j z
  rw [onLog, coeff_mk]
  have h : Complex.exp (kappa * z) ∈ ({0} : Set ℂ)ᶜ := Complex.exp_ne_zero _
  exact ((hF j).analyticAt (isOpen_compl_singleton.mem_nhds h)).comp_of_eq
    (by fun_prop) rfl

private theorem logLift_surj {x : ℂ} (hx : x ≠ 0) : ∃ z, Complex.exp (kappa * z) = x := by
  refine ⟨Complex.log x / kappa, ?_⟩
  rw [show kappa * (Complex.log x / kappa) = Complex.log x by
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ kappa_ne_zero, Complex.exp_log hx]

private theorem ChartMap.act_sameAt {P Q : ChartMap} {z : ℂ} {F : Series}
    (hZ : sameAt z P.Z Q.Z) (hR : sameAt z P.R Q.R) :
    sameAt z (P.act F) (Q.act F) := by
  intro m
  have h₁ : AgreeBelow z (m + 1) P.Z Q.Z := fun j _ ↦ hZ j
  have h₂ : AgreeBelow z (m + 1) P.R Q.R := fun j _ ↦ hR j
  have hX : AgreeBelow z (m + 1) (X : Series) X := fun _ _ ↦ rfl
  exact (h₁.pull (by omega) (hX.mul h₂) F)
    m (Nat.lt_succ_self _)

private theorem numerator_jet_sameAt {i : Patch g.S} {m : ℕ} {a : Am g.S m}
    {u v : Plane → ℂ} (hu : Numerator i a u) (hv : Numerator i a v)
    {z : ℂ} (hz : z ∈ i.U) : sameAt z (jet u) (jet v) := by
  have h := numerator_unique hu hv hz
  have hc : Tendsto (fun w : ℂ ↦ (z, w)) (𝓝 0) (𝓝 (z, (0 : ℂ))) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  intro j
  rw [jet, jet, coeff_mk, coeff_mk]
  have he : (fun w ↦ u (z, w)) =ᶠ[𝓝 0] (fun w ↦ v (z, w)) := hc.eventually h
  rw [he.iteratedDeriv_eq j]

theorem StandardExpansion.unique {h : Walls d} {μ : ℝ} {m : ℕ} {a : Am g.S m}
    {F G : Series} (hΩ : Normalized g Ω) (hF : StandardExpansion g Ω h μ a F)
    (hG : StandardExpansion g Ω h μ a G) : F = G := by
  obtain ⟨hFh, hF0, B, hB, hFl⟩ := hF
  obtain ⟨hGh, hG0, B', hB', hGl⟩ := hG
  have hsame := (hB.unique hΩ hB').2
  have hAct (i : g.Chart) : sameOn i.U ((B i).act (onLog F)) ((B i).act (onLog G)) := by
    obtain ⟨u, hu, hFu⟩ := hFl i
    obtain ⟨v, hv, hGv⟩ := hGl i
    intro z hz n
    have hu' : AgreeBelow z (n + 1) (jet u) (jet v) := fun j _ ↦ numerator_jet_sameAt hu hv hz j
    have hR : AgreeBelow z (n + 1) (B i).R (B' i).R := fun j _ ↦ (hsame i).2 z hz j
    have he := ((hR.pow m).mul hu') n (Nat.lt_succ_self _)
    exact (hFu z hz n).trans (he.trans ((hGv z hz n).symm.trans
      ((B i).act_sameAt ((hsame i).1 z hz) ((hsame i).2 z hz) n).symm))
  have hdiff (j : ℕ) : coeff j F = coeff j G := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
        funext x
        by_cases hx : x = 0
        · subst x
          rw [hF0, hG0]
        obtain ⟨z, rfl⟩ := logLift_surj hx
        obtain ⟨i, hz⟩ := patch_cover g.S z
        have hFa := entire_onLog hFh
        have hGa := entire_onLog hGh
        have ho (k : ℕ) (hk : k < j) : coeff k (onLog (F - G)) = 0 := by
          funext z
          rw [onLog, coeff_mk, map_sub, ih k hk, sub_self]
          rfl
        have hV : coeff 0 ((X : Series) * (B i).R) z = 0 := by simp
        have hZ := (hB.1.Z0 i hz)
        have hV1 : coeff 1 ((X : Series) * (B i).R) z ≠ 0 := by
          rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
          exact fun h0 ↦ by
            have hh := ((hB.1 i).2.2.1 z hz).2
            rw [h0, zero_mul] at hh
            exact zero_ne_one hh
        have hvan : coeff j ((B i).act (onLog (F - G))) z = 0 := by
          have hmap : onLog (F - G) = onLog F - onLog G := by
            ext k w
            simp [onLog]
          have he := pull_add_at (Z := (B i).Z) (V := X * (B i).R) (z := z)
            (F := onLog (F - G)) (G := onLog G)
            (fun k ↦ by rw [hmap, map_sub]; exact (hFa k _).sub (hGa k _))
            (fun k ↦ hGa k _) j
          change coeff j ((B i).act (onLog (F - G) + onLog G)) z =
            coeff j ((B i).act (onLog (F - G)) + (B i).act (onLog G)) z at he
          rw [hmap, sub_add_cancel, map_add, Pi.add_apply] at he
          rw [hAct i z hz j, eq_comm, add_eq_right] at he
          rw [hmap]
          exact he
        have he := coeff_pull_of_vanish (F := onLog (F - G)) (Z := (B i).Z) hV j
          (fun k hk ↦ by rw [ho k hk])
        change coeff j ((B i).act (onLog (F - G))) z = _ at he
        rw [hvan, eq_comm, mul_eq_zero] at he
        have he' := he.resolve_right (pow_ne_zero _ hV1)
        rw [hZ, onLog, coeff_mk, map_sub, Pi.sub_apply, sub_eq_zero] at he'
        exact he'
  ext j x
  exact congrFun (hdiff j) x

end EllipticNeighborhoods
