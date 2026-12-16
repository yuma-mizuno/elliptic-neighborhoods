module

public import FormalNeighborhoods.Harmonic.Hamilton.Constant

/-! A one-slope transport is the exponential of its integrated Hamiltonian.
The auxiliary coordinate scales the horizontal path from zero to one. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set
open scoped Topology ContDiff

variable {d : Data}

/-- An entire Hamiltonian obtained by multiplying the fixed wall series by a complex scalar. -/
def scaledWall (h : Walls d) (q : ℚ) (w : ℕ → ℂ) : entireSeries :=
  ⟨wall (d := d) (fun m j ↦ w m * h m j) q,entire_wall _ _⟩

theorem scaledWall_positive (h : Walls d) (q : ℚ) (w : ℕ → ℂ) :
    JetEq 1 (scaledWall h q w).val 0 := wall_positive _ _

theorem coeff_scaledWall (h : Walls d) (q : ℚ) (w : ℕ → ℂ) (m : ℕ) (z : ℂ) :
    coeff m (scaledWall h q w).val z = w m * coeff m (wall h q) z := by
  simp only [scaledWall,wall,coeff_mk,Walls.entry]
  split_ifs <;> simp [mul_assoc]

theorem scaledWall_commute (h : Walls d) (q : ℚ) (u v : ℕ → ℂ) :
    bracket (scaledWall h q u).val (scaledWall h q v).val = 0 :=
  bracket_walls_same_slope _ _ _

/-- A Hamiltonian path obtained by scaling one wall by a time-dependent function. -/
def wallPath (h : Walls d) (q : ℚ) (u : ℕ → ℝ → ℂ)
    (hu : ∀ m, Continuous (u m)) : HamiltonPath where
  field s := (scaledWall h q (fun m ↦ u m s)).val
  positive _ := (scaledWall_positive _ _ _ 0 (by decide)).trans (map_zero _)
  entire _ := (scaledWall _ _ _).property
  continuous m := by
    simp only [coeff_scaledWall]
    have hc : Continuous (coeff m (wall h q)) :=
      continuous_iff_continuousAt.mpr fun z ↦ (entire_wall h q m z).continuousAt
    exact ((hu m).comp continuous_fst).mul (hc.comp continuous_snd)

namespace WallPath

variable (h : Walls d) (q : ℚ) (u v : ℕ → ℝ → ℂ)

/-- The horizontal Hamiltonian of the single-wall rectangle. -/
def hor (p : RectangleParameter) : Series :=
  (scaledWall h q (fun m ↦ p.2 * u m p.1)).val

/-- The vertical Hamiltonian of the single-wall rectangle. -/
def vert (p : RectangleParameter) : Series :=
  (scaledWall h q (fun m ↦ v m p.1)).val

theorem smooth_coeff (m : ℕ) : ContDiff ℝ ∞ (coeff m (wall h q)) :=
  ((show Differentiable ℂ (coeff m (wall h q)) from
    fun z ↦ (entire_wall h q m z).differentiableAt).contDiff).restrict_scalars ℝ

theorem hor_smooth (hu : ∀ m, ContDiff ℝ ∞ (u m)) : SmoothRectangleSeries (hor h q u) := by
  intro m
  simp only [hor,coeff_scaledWall]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).mul
    ((hu m).comp (by fun_prop : ContDiff ℝ ∞ (fun p : RectangleParameter × ℂ ↦ p.1.1)))).mul
    ((smooth_coeff h q m).comp contDiff_snd)

theorem vert_smooth (hv : ∀ m, ContDiff ℝ ∞ (v m)) : SmoothRectangleSeries (vert h q v) := by
  intro m
  simp only [vert,coeff_scaledWall]
  exact ((hv m).comp (by fun_prop : ContDiff ℝ ∞ (fun p : RectangleParameter × ℂ ↦ p.1.1))).mul
    ((smooth_coeff h q m).comp contDiff_snd)

/-- The flat Hamiltonian rectangle associated with the scalar functions multiplying a single wall.
-/
def rect (hu : ∀ m, ContDiff ℝ ∞ (u m)) (hv : ∀ m, ContDiff ℝ ∞ (v m))
    (hd : ∀ m s, HasDerivAt (v m) (u m s) s) : HamiltonRectangle where
  horizontal := hor h q u
  vertical := vert h q v
  horizontal_smooth := hor_smooth h q u hu
  vertical_smooth := vert_smooth h q v hv
  horizontal_entire _ := (scaledWall _ _ _).property
  vertical_entire _ := (scaledWall _ _ _).property
  horizontal_positive _ := (scaledWall_positive _ _ _ 0 (by decide)).trans (map_zero _)
  vertical_positive _ := (scaledWall_positive _ _ _ 0 (by decide)).trans (map_zero _)
  curvature := by
    rintro ⟨s,t⟩
    rw [show bracket (hor h q u (s,t)) (vert h q v (s,t)) = 0 from scaledWall_commute h q _ _,
      add_zero, sub_eq_zero]
    ext m z
    have e := hasDerivAt_rectangleRight (hor_smooth h q u hu) s t m z
    have f := hasDerivAt_rectangleLeft (vert_smooth h q v hv) s t m z
    simp only [hor,coeff_scaledWall] at e
    simp only [vert,coeff_scaledWall] at f
    have co : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    exact (e.unique ((co.mul_const _).mul_const _)).trans (by
      rw [one_mul]; exact ((hd m s).mul_const _).unique f)

end WallPath

theorem transport_wallPath (h : Walls d) (q : ℚ) (u v : ℕ → ℝ → ℂ)
    (hu : ∀ m, ContDiff ℝ ∞ (u m)) (hv : ∀ m, ContDiff ℝ ∞ (v m))
    (hd : ∀ m s, HasDerivAt (v m) (u m s) s) (a b : ℝ) (ha : ∀ m, v m a = 0)
    (F : entireSeries) :
    transport (wallPath h q u (fun m ↦ (hu m).continuous)) a b F =
      transport (constPath (scaledWall h q (fun m ↦ v m b)) (scaledWall_positive _ _ _)) 0 1 F := by
  let P := WallPath.rect h q u v hu hv hd
  have e0 : P.horizontalPath 0 = HamiltonPath.zero := by
    apply HamiltonPath.ext
    intro t
    change (scaledWall h q (fun m ↦ (↑(0:ℝ) : ℂ) * u m t)).val = 0
    ext j z
    simp [coeff_scaledWall]
  have e1 : P.horizontalPath 1 = wallPath h q u (fun m ↦ (hu m).continuous) := by
    apply HamiltonPath.ext
    intro t
    change (scaledWall h q (fun m ↦ (↑(1:ℝ) : ℂ) * u m t)).val =
      (scaledWall h q (fun m ↦ u m t)).val
    simp
  have ea : P.verticalPath a = HamiltonPath.zero := by
    apply HamiltonPath.ext
    intro t
    change (scaledWall h q (fun m ↦ v m a)).val = 0
    ext j z
    simp [coeff_scaledWall,ha]
  have eb : P.verticalPath b =
      constPath (scaledWall h q (fun m ↦ v m b)) (scaledWall_positive _ _ _) :=
    HamiltonPath.ext fun _ ↦ rfl
  have e := rectangle P a 0 b 1 F
  rwa [e0,e1,ea,eb,transport_zero_path,transport_zero_path,eq_comm] at e

end FormalNeighborhoods
