module

public import FormalNeighborhoods.Harmonic.Projection.Wall.Residue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The determinant of the homogeneous coordinates and their two partial
derivatives transforms by the cube of a change of homogeneous lift. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries

/-- The matrix of cubic coordinates and their derivatives in the base and transverse directions. -/
def cubicMatrix (y : Fin 3 → Series) : Matrix (Fin 3) (Fin 3) Series :=
  Matrix.of fun i ↦ ![y i, dz (y i), derivative (y i)]

/-- The coefficient series of the cubic volume in formal transverse coordinates. -/
def cubicVolume (y : Fin 3 → Series) : Series := (cubicMatrix y).det

private theorem cubic_entries {y : Fin 3 → Series} (ey : ∀ i, Entire (y i))
    (py : ∀ i, PeriodicSeries (y i)) (i j : Fin 3) :
    Entire (cubicMatrix y i j) ∧ PeriodicSeries (cubicMatrix y i j) := by
  fin_cases j
  · exact ⟨ey i, py i⟩
  · exact ⟨(ey i).dz, (py i).dz⟩
  · change Entire (derivative (y i)) ∧ PeriodicSeries (derivative (y i))
    constructor
    · intro k z
      rw [coeff_derivative]
      change AnalyticAt ℂ (fun w ↦ coeff (k + 1) (y i) w * ((k : ℂ) + 1)) z
      exact (ey i (k+1) z).mul analyticAt_const
    · intro k z
      simp only [coeff_derivative, Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.natCast_apply, py i (k+1) z]

private theorem periodicSum {F G : Series} (a : PeriodicSeries F) (b : PeriodicSeries G) :
    PeriodicSeries (F+G) := by
  intro k z
  simp only [map_add, Pi.add_apply, a k z, b k z]

private theorem act_det (G : ChartMap) (M : Matrix (Fin 3) (Fin 3) Series)
    (e : ∀ i j, Entire (M i j)) : G.act M.det = (M.map G.act).det := by
  simp only [Matrix.det_fin_three, Matrix.map_apply]
  simp (disch := solve | repeat' first | apply Entire.sub | apply Entire.add | apply Entire.mul | apply e)
    only [ChartMap.act_sub, ChartMap.act_add, ChartMap.act_mul]

theorem cubicVolume_scale (y : Fin 3 → Series) (Λ : Series) (el : Entire Λ)
    (ey : ∀ i, Entire (y i)) :
    cubicVolume (fun i ↦ Λ * y i) = cubicVolume y * Λ ^ 3 := by
  let L : Matrix (Fin 3) (Fin 3) Series :=
    !![Λ,dz Λ,derivative Λ; 0,Λ,0; 0,0,Λ]
  have h : cubicMatrix (fun i ↦ Λ * y i) = cubicMatrix y * L := by
    ext i j : 2
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, cubicMatrix, L,
      dz_mul el (ey i), Derivation.leibniz, smul_eq_mul] <;> ring
  have hL : L.det = Λ^3 := by simp [L, Matrix.det_fin_three]; ring
  rw [cubicVolume,h,Matrix.det_mul,hL,cubicVolume]

theorem ChartMap.isVolume_cubic (G : ChartMap) (y : Fin 3 → Series) (Λ : Series)
    (ez : Entire G.Z) (er : Entire G.R) (ey : ∀ i, Entire (y i))
    (py : ∀ i, PeriodicSeries (y i)) (el : Entire Λ)
    (hy : ∀ i, G.act (y i) = Λ * y i) (hR : G.R = Λ ^ 3)
    (hu : coeff 0 (cubicVolume y) = 1) : G.IsVolume (cubicVolume y) := by
  have e i j := (cubic_entries ey py i j).1
  have p i j := (cubic_entries ey py i j).2
  refine ⟨?_, ?_, by simp [hu], ?_⟩
  · rw [cubicVolume,Matrix.det_fin_three]
    repeat' first | apply Entire.add | apply Entire.sub | apply Entire.mul | apply e
  · rw [cubicVolume,Matrix.det_fin_three]
    repeat' first | apply periodicSum | apply PeriodicSeries.sub | apply PeriodicSeries.mul | apply p
  let J : Matrix (Fin 3) (Fin 3) Series :=
    !![1,0,0; 0,dz G.Z,derivative G.Z; 0,dz (X*G.R),derivative (X*G.R)]
  have h : cubicMatrix (fun i ↦ G.act (y i)) = (cubicMatrix y).map G.act * J := by
    ext i j : 2
    have hc := Series.pull_chain_entire .horizontal ez (Entire.X.mul er) (ey i) (coeff_zero_X_mul _)
    have hd := Series.pull_chain_entire .vertical ez (Entire.X.mul er) (ey i) (coeff_zero_X_mul _)
    simp only [Series.Axis.diff] at hc hd
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, cubicMatrix, J, ChartMap.act, hc, hd]
  have hJ : J.det = G.logJac := by
    simp [J, Matrix.det_fin_three, logJac_eq_jacobian, Series.jacobian]
    ring
  calc
    G.act (cubicVolume y) * G.logJac = cubicVolume (fun i ↦ G.act (y i)) := by
      rw [cubicVolume, act_det G _ e, cubicVolume, h, Matrix.det_mul, hJ]
    _ = _ := by simp_rw [hy]; rw [cubicVolume_scale y Λ el ey, hR]

end FormalNeighborhoods
