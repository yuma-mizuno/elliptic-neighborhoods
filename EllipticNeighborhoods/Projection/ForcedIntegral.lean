module

public import EllipticNeighborhoods.Projection.Forced
public import EllipticNeighborhoods.Projection.PoleTransport
public import EllipticNeighborhoods.Projection.WallAction

/-! Pairing the inhomogeneous Hamiltonian with a backward-transported pole germ. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter
open scoped Topology

private theorem periodic_deriv {f : ℂ → ℂ} (h : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro z
  have he := deriv_comp_add_const f (1 : ℂ) z
  rw [show (fun w : ℂ ↦ f (w + 1)) = f from funext h] at he
  exact he.symm

/-- The forced solution is periodic when both fields are periodic. -/
theorem Forced.periodic (B V : HamiltonPath) (a t : ℝ)
    (hB : ∀ s, PeriodicSeries (B.field s)) (hV : ∀ s, PeriodicSeries (V.field s)) :
    PeriodicSeries (Forced.solution B V a t).val := by
  suffices hh : ∀ n s, Function.Periodic (coeff n (Forced.solution B V a s).val) 1 from
    fun n ↦ hh n t
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro s z
      rw [Forced.integral, Forced.integral]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      let F := fun t ↦ (Forced.solution B V a t).val
      have he : coeff n (bracket (B.field r) (F r)) (z + 1) =
          coeff n (bracket (B.field r) (F r)) z := by
        rw [coeff_bracket_forcing B F, coeff_bracket_forcing B F]
        simp only [transportForcing]
        apply congrArg (fun x : ℂ ↦ kappa⁻¹ * x)
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [F, hB r (n - j.val) z, periodic_deriv (hB r (n - j.val)) z,
          ih j.val j.isLt r z, periodic_deriv (ih j.val j.isLt r) z]
      simp only [Forced.rhs, map_add, Pi.add_apply, hV r n z]
      rw [he]

private theorem continuous_coeff_mul_family {F G : ℝ → Series}
    (cF : ∀ j, Continuous fun q : ℝ × ℂ ↦ coeff j (F q.1) q.2)
    (cG : ∀ j, Continuous fun q : ℝ × ℂ ↦ coeff j (G q.1) q.2) (j : ℕ) :
    Continuous fun q : ℝ × ℂ ↦ coeff j (F q.1 * G q.1) q.2 := by
  simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply]
  exact continuous_finsetSum _ fun k _ ↦ (cF k.1).mul (cG k.2)

theorem transverseCT_add_of_entire {F G : Series} (hF : Entire F) (hG : Entire G)
    (m : ℕ) : transverseCT m (F + G) = transverseCT m F + transverseCT m G := by
  simp only [transverseCT, map_add, Pi.add_apply]
  exact intervalIntegral.integral_add
    (((show Differentiable ℂ (coeff m F) from fun z ↦ (hF m z).differentiableAt).continuous.comp
      Complex.continuous_ofReal).intervalIntegrable _ _)
    (((show Differentiable ℂ (coeff m G) from fun z ↦ (hG m z).differentiableAt).continuous.comp
      Complex.continuous_ofReal).intervalIntegrable _ _)

/-- Integration of the forcing along the pole transport computes the final variation pairing. -/
theorem transverseCT_forced_integral (d : Data) (B V : HamiltonPath) (a b : ℝ)
    (F : entireSeries) (m : ℕ) (hB : ∀ s, PeriodicSeries (B.field s))
    (hV : ∀ s, PeriodicSeries (V.field s)) (hF : PeriodicSeries F.val) :
    transverseCT m ((Forced.solution B V a b).val * F.val) =
      ∫ s in a..b, transverseCT m (V.field s *
        poleImage m (transportAlgEquiv B b s).toAlgHom F) := by
  let K := Forced.solution B V a
  let P := fun s ↦ poleImage m (transportAlgEquiv B b s).toAlgHom F
  let G := fun s ↦ (K s).val * P s
  let S := fun s ↦ V.field s * P s
  let R := fun s ↦ S s + poleBracket m (B.field s) (G s)
  have eP (s : ℝ) : Entire (P s) := entire_poleImage_transport d B b s F hB hF m
  have cP (j : ℕ) : Continuous (fun q : ℝ × ℂ ↦ coeff j (P q.1) q.2) :=
    continuous_poleImage_transport d B b F hB hF m j
  have eG (s : ℝ) : Entire (G s) := (K s).property.mul (eP s)
  have cG (j : ℕ) : Continuous (fun q : ℝ × ℂ ↦ coeff j (G q.1) q.2) :=
    continuous_coeff_mul_family (F := fun s ↦ (K s).val) (Forced.continuous B V a) cP j
  have cS (j : ℕ) : Continuous (fun q : ℝ × ℂ ↦ coeff j (S q.1) q.2) :=
    continuous_coeff_mul_family V.continuous cP j
  have cR (j : ℕ) : Continuous (fun q : ℝ × ℂ ↦ coeff j (R q.1) q.2) := by
    simp only [R, map_add, Pi.add_apply]
    exact (cS j).add (continuous_poleBracket_family m B.entire eG B.continuous cG j)
  have hDeriv (s : ℝ) : SeriesDerivative G (R s) s := by
    have dP : SeriesDerivative P (poleBracket m (B.field s) (P s)) s :=
      fun j z ↦ hasDerivAt_poleImage_transport d B b s F hB hF m j z
    have dK := Forced.deriv B V a s
    have he := dK.mul dP
    change SeriesDerivative G
      ((V.field s + bracket (B.field s) (K s).val) * P s +
        (K s).val * poleBracket m (B.field s) (P s)) s at he
    rw [add_mul, add_assoc, ← poleBracket_leibniz m (K s).property (eP s)] at he
    exact he
  have hpG (s : ℝ) : PeriodicSeries (G s) :=
    (Forced.periodic B V a s hB hV).mul d (periodic_poleImage_transport d B b s F hB hF m)
  have hct (s : ℝ) : HasDerivAt (fun t ↦ transverseCT m (G t)) (transverseCT m (S s)) s := by
    let H : ℝ × ℝ → ℝ × ℂ := fun q ↦ (q.1, q.2)
    have hH : Continuous H := continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
    have he := hasDerivAt_integral_real_of_continuous_time ((cG m).comp hH) ((cR m).comp hH)
      (fun t r ↦ hDeriv t m (r : ℂ)) 0 1 s
    change HasDerivAt (fun t ↦ transverseCT m (G t)) (transverseCT m (R s)) s at he
    have hR : transverseCT m (R s) = transverseCT m (S s) := by
      change transverseCT m (S s + poleBracket m (B.field s) (G s)) = _
      rw [transverseCT_add_of_entire ((V.entire s).mul (eP s))
        (entire_poleBracket (B.entire s) (eG s)), transverseCT_poleBracket m
          (B.entire s) (eG s) (hB s) (hpG s), add_zero]
    rwa [hR] at he
  have hS : Continuous (fun s ↦ transverseCT m (S s)) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s r ↦ coeff m (S s) (r : ℂ))
      ((cS m).comp (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))) 0 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hct s) (hS.intervalIntegrable a b)
  change (∫ s in a..b, transverseCT m (S s)) = transverseCT m (G b) - transverseCT m (G a) at he
  have ha : G a = 0 := by
    change (Forced.solution B V a a).val * P a = 0
    rw [Forced.initial, Subalgebra.coe_zero, zero_mul]
  have hb : G b = (Forced.solution B V a b).val * F.val := by
    change (K b).val * poleImage m (transportAlgEquiv B b b).toAlgHom F = _
    rw [poleImage_transport_refl]
  rw [ha, hb, show transverseCT m 0 = 0 by simp [transverseCT], sub_zero] at he
  exact he.symm

end EllipticNeighborhoods
