module

public import FormalNeighborhoods.Harmonic.Projection.Product
public import FormalNeighborhoods.Analytic.MarkedIso

/-! Reconstruction of holomorphic coefficients from smooth solutions to
the deformed Cauchy–Riemann equation. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}


/-- Coefficientwise smoothness over the real coordinates of the base. -/
def SmoothCoeffs (U : Series) : Prop := ∀ j, ContDiff ℝ ∞ (coeff j U)

theorem kernel_difference_at {U V A B : Series} (eU : SmoothCoeffs U) (eV : SmoothCoeffs V)
    (hu : kernelOp d A U = 0) (hv : kernelOp d B V = 0)
    (hA : JetEq m A B) (hZ : JetEq m U V) (z : ℂ) :
    normalD d.τ (coeff m U - coeff m V) z =
      -(m : ℂ) * (coeff m A - coeff m B) z * coeff 0 (nabla d U) z := by
  have ha : AgreeAt z m A B := fun k hk ↦ congrFun (hA k hk) z
  have hn : AgreeAt z m (nabla d U) (nabla d V) := by
    intro k hk
    simp only [nabla, coeff_mk, hZ _ hk]
  have he := sub_eq_zero.mpr (congrArg (fun W : Series ↦ coeff m W z) (hu.trans hv.symm))
  rw [kernelOp, kernelOp, map_add, map_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm,
    coeff_mul_diff ha.euler hn, coeff_euler, coeff_euler, coeff_euler, D, D,
    coeff_mk, coeff_mk] at he
  simp only [Pi.mul_apply, Pi.natCast_apply, Nat.cast_zero, Pi.zero_apply, zero_mul,
    add_zero] at he
  have h₁ := (eU m).differentiable (by simp) z
  have h₂ := (eV m).differentiable (by simp) z
  rw [normalD, TauCeti.conjWirtingerDeriv_sub h₁ h₂,
    show ∀ f g : ℂ → ℂ, (TauCeti.conjWirtingerDeriv f z - TauCeti.conjWirtingerDeriv g z) 1 =
      TauCeti.conjWirtingerDeriv f z 1 - TauCeti.conjWirtingerDeriv g z 1 from fun _ _ ↦ rfl,
    mul_sub, Pi.sub_apply]
  unfold normalD at he
  linear_combination he

namespace HarmonicChart

variable (s : HarmonicChart h μ)

theorem smooth_pull {F : Series} (hF : Entire F) : SmoothCoeffs (pull s.Z s.T F) := by
  intro j
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact contDiffAt_coeff_pull (fun i ↦ (s.smoothZ i).contDiffAt)
    (fun i ↦ (s.smoothT i).contDiffAt) (fun i ↦ hF i _) j

theorem kernel_pull {F : Series} (hF : Entire F) :
    kernelOp d (thetaPotential s.c) (pull s.Z s.T F) = 0 := by
  ext i z
  exact pull_kernel_at (fun j ↦ (s.smoothZ j).contDiffAt)
    (fun j ↦ (s.smoothT j).contDiffAt) (by rw [show coeff 0 s.Z = id from funext s.base]; exact analyticAt_id)
    (by rw [s.normal_zero]) (by rw [s.kernelZ]; exact fun _ ↦ rfl)
    (by rw [s.kernelT]; exact fun _ ↦ rfl) (fun j ↦ hF j _) i

theorem correction_entire {U F : Series} (hU : SmoothCoeffs U)
    (hu : kernelOp d (thetaPotential s.c) U = 0) (hF : Entire F)
    (he : JetEq m U (pull s.Z s.T F)) :
    Differentiable ℂ (coeff m U - coeff m (pull s.Z s.T F)) := by
  intro z
  have ep := s.smooth_pull hF
  apply (normalD_eq_zero_iff d.hτ (((hU m).sub (ep m)).differentiable (by simp) z)).mp
  change normalD d.τ (coeff m U - coeff m (pull s.Z s.T F)) z = 0
  rw [kernel_difference_at hU ep hu (s.kernel_pull hF) (fun _ _ ↦ rfl) he z]
  simp

open WallConstantTerm

theorem pull_injective {F G : Series} (eF : Entire F) (eG : Entire G)
    (e : pull s.Z s.T F = pull s.Z s.T G) : F = G := by
  ext j z
  exact sameOn_of_pull_sameOn (Z := s.Z) (V := s.T) (U := Set.univ) isOpen_univ
    (F := F) (G := G)
    (fun i z _ ↦ (eF i z).differentiableAt.differentiableWithinAt)
    (fun i z _ ↦ (eG i z).differentiableAt.differentiableWithinAt)
    (fun z _ ↦ s.base z) (fun z _ ↦ congrFun s.normal_zero z)
    (fun z _ ↦ by rw [s.normal_one]; exact one_ne_zero)
    (by rw [e]; exact fun _ _ _ ↦ rfl) z trivial j

theorem existsUnique_pull {U : Series} (hU : SmoothCoeffs U)
    (hu : kernelOp d (thetaPotential s.c) U = 0) :
    ∃! F, Entire F ∧ pull s.Z s.T F = U := by
  let correction (n : ℕ) (F : Series) := monomial n (coeff n U - coeff n (pull s.Z s.T F))
  let approx : ℕ → Series := Nat.rec 0 fun n F ↦ F + correction n F
  have hagree (n) : JetEq n (approx (n + 1)) (approx n) := by
    intro k hk
    change coeff k (approx n + correction n (approx n)) = _
    unfold correction
    rw [map_add,coeff_monomial,ite_eq_right (show k ≠ n by omega), add_zero]
  have ha (n : ℕ) : Entire (approx n) ∧ JetEq n U (pull s.Z s.T (approx n)) := by
    induction n with
    | zero => exact ⟨Entire.zero, fun _ hj ↦ by omega⟩
    | succ n ih =>
      have hc : Entire (correction n (approx n)) := by
        intro j z
        unfold correction
        rw [coeff_monomial]
        split
        · exact (s.correction_entire hU hu ih.1 ih.2).analyticAt z
        · exact analyticAt_const
      refine ⟨ih.1.add hc,?_⟩
      intro k hk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkn | rfl
      · exact (ih.2 _ hkn).trans ((hagree n).pull_input _ _ k hkn).symm
      funext z
      have hA := pull_add_at (Z := s.Z) (V := s.T) (F := approx k)
        (G := correction k (approx k)) (z := z) (fun j ↦ ih.1 j _) (fun j ↦ hc j _) k
      have hvan : ∀ j < k, coeff j (correction k (approx k)) =ᶠ[𝓝 (coeff 0 s.Z z)] 0 :=
        fun j hj ↦ by simp [correction, coeff_monomial, show j ≠ k by omega]
      change _ = coeff k (pull s.Z s.T (approx k + correction k (approx k))) z
      rw [hA, map_add, Pi.add_apply, coeff_pull_of_vanish (congrFun s.normal_zero z) k hvan]
      unfold correction
      rw [coeff_monomial, ite_eq_left rfl, s.base, s.normal_one,Pi.one_apply,one_pow,mul_one,
        Pi.sub_apply]
      ring
  have he (j : ℕ) : JetEq (j+1) (assemble approx) (approx (j+1)) :=
    assemble_spec approx hagree (j+1)
  have eF : Entire (assemble approx) := by
    intro j z
    rw [he j j (by omega)]
    exact (ha (j+1)).1 j z
  have e : pull s.Z s.T (assemble approx) = U := PowerSeries.ext fun j ↦
    ((he j).pull_input s.Z s.T j (by omega)).trans ((ha (j+1)).2 j (by omega)).symm
  exact ⟨_,⟨eF,e⟩,fun G hG ↦ s.pull_injective hG.1 eF (hG.2.trans e.symm)⟩

end HarmonicChart
end FormalNeighborhoods
