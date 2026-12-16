module

public import FormalNeighborhoods.Deformation.Weights

/-!
# Weighted polynomial operations on parameter functions

Weighted homogeneity is preserved under linear combinations in a fixed weight and under substitution of parameter functions of the matching weights.
-/

public section
noncomputable section
namespace FormalNeighborhoods.Deformation
open MvPolynomial
variable {d : Data} {μ : ℝ} {m n : ℕ} {r k : ℕ}
variable {I J : Type} {w : I → ℕ} {v : J → ℕ} {p : MvPolynomial I ℂ}

variable {f g : (I → ℂ) → ℂ}

theorem weight_zero (w : I → ℕ) (m : ℕ) : HasWeight w m (fun _ ↦ 0) :=
  ⟨0,isWeightedHomogeneous_zero _ _ _,fun _ ↦ (map_zero _).symm⟩

theorem weight_X (w : I → ℕ) (i : I) : HasWeight w (w i) (fun x ↦ x i) :=
  ⟨X i,isWeightedHomogeneous_X _ _ _,fun _ ↦ (eval_X _).symm⟩

theorem weight_add (hf : HasWeight w m f) (hg : HasWeight w m g) :
    HasWeight w m (fun x ↦ f x + g x) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨_,hp.add hq,fun x ↦ by simp only [ep,eq,map_add]⟩

theorem weight_sub (hf : HasWeight w m f) (hg : HasWeight w m g) :
    HasWeight w m (fun x ↦ f x - g x) := by
  obtain ⟨p,hp,ep⟩ := hf
  obtain ⟨q,hq,eq⟩ := hg
  exact ⟨_,hp.sub hq,fun x ↦ by simp only [ep,eq,map_sub]⟩

theorem weight_scale (hf : HasWeight w m f) (c : ℂ) :
    HasWeight w m (fun x ↦ c * f x) := by
  obtain ⟨p,hp,ep⟩ := hf
  exact ⟨_,hp.C_mul c,fun x ↦ by simp only [ep,map_mul,eval_C]⟩

theorem weight_sum {K : Type} [Fintype K] {F : (I → ℂ) → K → ℂ}
    (h : ∀ i, HasWeight w m (fun x ↦ F x i)) :
    HasWeight w m (fun x ↦ ∑ i, F x i) := by
  unfold HasWeight at h
  choose p hp ep using h
  exact ⟨_,IsWeightedHomogeneous.sum Finset.univ p m (fun i _ ↦ hp i),fun x ↦ by simp [map_sum,ep]⟩

theorem subst_weight {y : (J → ℂ) → I → ℂ}
    (hy : ∀ i, HasWeight v (w i) (fun x ↦ y x i))
    (hf : HasWeight w m f) : HasWeight v m (fun x ↦ f (y x)) := by
  obtain ⟨p,hp,ep⟩ := hf
  simp_rw [ep]
  clear ep
  unfold HasWeight at hy
  choose P hP eP using hy
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using weight_zero v m
  | add p q _ _ a b => simpa only [map_add] using weight_add a b
  | monomial a r ha =>
    have h := IsWeightedHomogeneous.prod a.support (fun i ↦ P i ^ a i)
      (fun i ↦ a i • w i) (fun i _ ↦ (hP i).pow _)
    change IsWeightedHomogeneous v _ (a.weight w) at h
    rw [ha] at h
    refine ⟨_,h.C_mul r,fun x ↦ ?_⟩
    dsimp only
    rw [eval_monomial,map_mul,eval_C,map_prod]
    simp only [Finsupp.prod,eP,map_pow]

end FormalNeighborhoods.Deformation
