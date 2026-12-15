module

public import EllipticNeighborhoods.Analysis.Cover
public import EllipticNeighborhoods.Formal.JetCalculus

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology ContDiff

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {S : Surface d}
  {m : ℕ} {z : ℂ}


namespace Cylinder

def q (z : ℂ) : ℂ := Complex.exp (kappa * z)

theorem deriv_q (z : ℂ) : HasStrictDerivAt q (q z * kappa) z := by
  unfold q
  simpa only [id_eq, mul_one] using ((hasStrictDerivAt_id z).const_mul kappa).cexp

theorem q_ne (z : ℂ) : q z * kappa ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) kappa_ne_zero

theorem q_open : IsOpenMap q :=
  isOpenMap_iff_nhds_le.mpr fun w ↦ ((deriv_q w).map_nhds_eq (q_ne w)).ge

theorem q_fiber (z w : ℂ) : q w = q z ↔ ∃ a : ℤ, w = z + a := by
  rw [q, q, Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro a
  change kappa * w = kappa * z + a * kappa ↔ _
  rw [mul_comm (a : ℂ), ← mul_add, mul_right_inj' kappa_ne_zero]

theorem q_inj (i : Patch S) : Set.InjOn q i.U := by
  intro z hz w hw h
  obtain ⟨a, rfl⟩ := (q_fiber _ _).mp h
  exact i.injOn hz hw (by simpa [Data.shift] using d.proj_shift (a,0) w)

theorem differentiable_q {F : ℂ → ℂ} (h : DifferentiableAt ℂ (F ∘ q) z) :
    DifferentiableAt ℂ F (q z) := by
  let l := HasStrictDerivAt.localInverse q _ z (deriv_q z) (q_ne z)
  have hl : DifferentiableAt ℂ l (q z) :=
    ((deriv_q z).to_localInverse (q_ne z)).hasDerivAt.differentiableAt
  have he : l (q z) = z := ((deriv_q z).eventually_left_inverse (q_ne z)).self_of_nhds
  apply DifferentiableAt.congr_of_eventuallyEq
    ((show DifferentiableAt ℂ (F ∘ q) (l (q z)) by rw [he]; exact h).comp _ hl)
  exact ((deriv_q z).eventually_right_inverse (q_ne z)).mono fun _ e ↦ congrArg F e.symm

/-- Additive Cousin splitting on charts of the cylinder, expressed directly
in the lifted variable. The overlap label is the integral translation. -/
theorem split (c : Patch S → Patch S → ℤ → ℂ → ℂ)
    (hc : ∀ i j (a : ℤ) z, z ∈ i.U → z + (a : ℂ) ∈ j.U → DifferentiableAt ℂ (c i j a) z)
    (ht : ∀ i j k (a b : ℤ) z, z ∈ i.U → z + (a : ℂ) ∈ j.U → z + a + (b : ℂ) ∈ k.U →
      c i j a z + c j k b (z + a) = c i k (a+b) z) :
    ∃ B : Patch S → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (B i) i.U) ∧
      ∀ i j (a : ℤ) z, z ∈ i.U → z + (a : ℂ) ∈ j.U → c i j a z - B i z + B j (z+a) = 0 := by
  classical
  let U := fun i : Patch S ↦ q '' (i.U : Set ℂ)
  have hu (i : Patch S) : IsOpen (U i) := q_open _ i.U.isOpen
  have ex (i j : Patch S) (x : ℂ) (hx : x ∈ U i ∩ U j) :
      ∃ (z : ℂ) (a : ℤ), z ∈ i.U ∧ z + (a : ℂ) ∈ j.U ∧ q z = x := by
    obtain ⟨⟨z, hz, rfl⟩, w, hw, he⟩ := hx
    obtain ⟨a, rfl⟩ := (q_fiber z w).mp he
    exact ⟨z,a,hz,hw,rfl⟩
  have ex' := ex
  choose Z A hZA using ex'
  let C := fun i j x ↦ if h : x ∈ U i ∩ U j then c i j (A i j x h) (Z i j x h) else 0
  have hC (i j : Patch S) (a : ℤ) (z : ℂ) (hi : z ∈ i.U) (hj : z + a ∈ j.U) :
      C i j (q z) = c i j a z := by
    have e := (q_fiber z (z+a)).mpr ⟨a,rfl⟩
    have hx : q z ∈ U i ∩ U j := ⟨⟨_,hi,rfl⟩,_,hj,e⟩
    obtain ⟨h₁,h₂,h₃⟩ := hZA i j (q z) hx
    have ez := q_inj i h₁ hi h₃
    have ea := q_inj j h₂ hj (((q_fiber _ _).mpr ⟨_,rfl⟩).trans (h₃.trans e.symm))
    rw [ez, add_right_inj] at ea
    simp only [C, dite_eq_left hx, ez, Int.cast_inj.mp ea]
  have hdiff (i j) : DifferentiableOn ℂ (C i j) (U i ∩ U j) := by
    intro x hx
    obtain ⟨z,a,hi,hj,rfl⟩ := ex i j x hx
    apply DifferentiableAt.differentiableWithinAt
    apply differentiable_q
    apply (hc i j a z hi hj).congr_of_eventuallyEq
    filter_upwards [i.U.isOpen.mem_nhds hi,
      (continuousAt_id.add continuousAt_const).eventually (j.U.isOpen.eventually_mem hj)]
      with w h₁ h₂ using hC i j a w h₁ h₂
  have cycle (i j k) : ∀ x ∈ U i ∩ U j ∩ U k, C i j x + C j k x + C k i x = 0 := by
    rintro x ⟨hx,hk⟩
    obtain ⟨z,a,hi,hj,rfl⟩ := ex i j x hx
    obtain ⟨w, hw, ew⟩ := hk
    have eq := (q_fiber z (z+a)).mpr ⟨a,rfl⟩
    obtain ⟨b, rfl⟩ := (q_fiber _ _).mp (ew.trans eq.symm)
    have hki : z + a + b + ((-(a+b) : ℤ) : ℂ) ∈ i.U := by
      convert hi using 1
      push_cast
      ring
    rw [hC i j a z hi hj, ← eq, hC j k b _ hj hw, eq, ← ew, hC k i _ _ hw hki]
    have h0 := ht i i i 0 0 z hi (by simpa) (by simpa)
    simp only [Int.cast_zero, add_zero, add_eq_left] at h0
    rw [ht i j k _ _ _ hi hj hw]
    have eadd : z + a + b = z + ((a+b : ℤ) : ℂ) := by simp [add_assoc]
    rw [eadd] at hw hki ⊢
    rw [ht i k i _ _ _ hi hw hki, add_neg_cancel, h0]
  obtain ⟨b,hb,he⟩ := split_lift_error hu hdiff cycle
  refine ⟨fun i ↦ b i ∘ q, fun i z hz ↦ ?_, fun i j a z hi hj ↦ ?_⟩
  · exact ((hb i).analyticOnNhd (hu i) _ ⟨_,hz,rfl⟩).comp
      (show AnalyticAt ℂ q z by unfold q; fun_prop)
  · have eq := (q_fiber z (z+a)).mpr ⟨a,rfl⟩
    simp only [Function.comp_apply, eq, ← hC i j a z hi hj]
    exact he i j _ ⟨⟨_,hi,rfl⟩,_,hj,eq⟩

end Cylinder
end EllipticNeighborhoods
