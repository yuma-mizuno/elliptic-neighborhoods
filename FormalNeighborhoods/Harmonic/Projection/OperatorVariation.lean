module

public import FormalNeighborhoods.Harmonic.Projection.Differentiation
public import FormalNeighborhoods.Harmonic.Projection.Wall.Residue

/-! Initial variations of filtered operators, with a chain rule on moving inputs. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set
open scoped Topology ContDiff

variable {F : ℂ → entireSeries}

theorem coe_sum_entire {ι : Type*} (s : Finset ι) (f : ι → entireSeries) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := map_sum entireSeries.val f s

theorem VarySeries.through (hf : VarySeries (fun t ↦ (F t).val)) (n : ℕ) :
    FiniteVariation (fun t (x : Fin n × ℂ) ↦ coeff x.1.val (F t).val x.2) := by
  classical
  have h (j : Fin n) : FiniteVariation (fun t (x : Fin n × ℂ) ↦
      (if x.1 = j then (1:ℂ) else 0) * coeff j.val (F t).val x.2) :=
    (FiniteVariation.const _).mul ((hf j.val).comp Prod.snd)
  simpa only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] using
    FiniteVariation.sum Finset.univ _ (fun j _ ↦ h j)

theorem VarySeries.expansion (hf : VarySeries (fun t ↦ (F t).val)) (n : ℕ) :
    ∃ (l : ℕ) (u : Fin l → ℂ → ℂ) (V : Fin l → entireSeries),
      (∀ i, DifferentiableAt ℂ (u i) 0) ∧
      ∀ t, JetEq n (F t).val (∑ i, u i t • V i : entireSeries).val := by
  obtain ⟨S,hS,hd,hf'⟩ := hf.through n
  have := (Submodule.fg_iff_finiteDimensional S).mp hS
  let B := Module.finBasis ℂ S
  choose s c he using fun i ↦ FiniteVariation.evaluation S hS (B.coord i)
  let V := fun i ↦ ∑ t ∈ s i, c i t • F t
  refine ⟨_,fun i ↦ (B i).val,V,fun i ↦ hd _ (B i).property,?_⟩
  intro t j hj
  funext z
  let p : S := ⟨_,hf' (⟨j,hj⟩,z)⟩
  have eq (i) : B.coord i p = coeff j (V i).val z := by
    rw [he]
    simp only [V,coe_sum_entire,Subalgebra.coe_smul,map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro w _
    rw [Algebra.smul_def,PowerSeries.algebraMap_apply,coeff_C_mul]
    rfl
  have ep := congrArg (fun q : S ↦ q.val t) (B.sum_repr p).symm
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,smul_eq_mul] at ep
  refine ep.trans ?_
  simp only [coe_sum_entire,Subalgebra.coe_smul,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Module.Basis.coord_apply,eq,mul_comm,Algebra.smul_def,PowerSeries.algebraMap_apply,coeff_C_mul]
  rfl

/-- An algebra map preserving agreement of transverse jets at every order. -/
def FilteredOperator (D : entireSeries →ₐ[ℂ] entireSeries) : Prop :=
  ∀ {m : ℕ} {F G : entireSeries}, JetEq m F.val G.val → JetEq m (D F).val (D G).val

/-- The derivative of the varying algebra map, acting on each input, is the bracket of its value at
zero with the specified Hamiltonian in the first slot. -/
def Infinitesimal (D : ℂ → entireSeries →ₐ[ℂ] entireSeries) (K : entireSeries) : Prop :=
  ∀ F, SeriesDerivative (fun t ↦ (D t F).val) (poissonBracket K (D 0 F)).val 0

theorem coeff_sum_entire {ι : Type*} (s : Finset ι) (u : ι → ℂ) (V : ι → entireSeries)
    (j : ℕ) (z : ℂ) :
    coeff j (∑ i ∈ s, u i • V i : entireSeries).val z =
      ∑ i ∈ s, u i * coeff j (V i).val z := by
  simp only [coe_sum_entire,Subalgebra.coe_smul,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def,PowerSeries.algebraMap_apply,coeff_C_mul]
  rfl

theorem Infinitesimal.moving {D : ℂ → entireSeries →ₐ[ℂ] entireSeries} {K W : entireSeries}
    (hD : Infinitesimal D K) (hfil : ∀ t, FilteredOperator (D t))
    (hf : VarySeries (fun t ↦ (F t).val))
    (hd : SeriesDerivative (fun t ↦ (F t).val) W.val 0) :
    SeriesDerivative (fun t ↦ (D t (F t)).val) (poissonBracket K (D 0 (F 0)) + D 0 W).val 0 := by
  intro j z
  obtain ⟨l,u,V,hu,he⟩ := hf.expansion (j+1)
  have he' : JetEq (j+1) W.val (∑ i, deriv (u i) 0 • V i : entireSeries).val := by
    intro k hk
    funext w
    rw [coeff_sum_entire]
    apply (hd k w).unique
    simp_rw [fun t ↦ he t k hk,coeff_sum_entire]
    exact HasDerivAt.fun_sum fun i _ ↦ (hu i).hasDerivAt.mul_const _
  let Y := fun t i ↦ coeff j (D t (V i)).val z
  let Z := fun i ↦ coeff j (poissonBracket K (D 0 (V i))).val z
  have E (t q : ℂ) : coeff j (D t (F q)).val z = ∑ i, u i q * Y t i := by
    rw [hfil t (he q) j (by omega),map_sum]
    simp_rw [map_smul]
    exact coeff_sum_entire _ _ _ _ _
  have E₀ : coeff j (poissonBracket K (D 0 (F 0))).val z = ∑ i, u i 0 * Z i := by
    apply (hD (F 0) j z).unique
    simp_rw [fun t ↦ E t 0]
    exact HasDerivAt.fun_sum fun i _ ↦ (hD (V i) j z).const_mul _
  have E₁ : coeff j (D 0 W).val z = ∑ i, deriv (u i) 0 * Y 0 i := by
    rw [hfil 0 he' j (by omega),map_sum]
    simp_rw [map_smul]
    exact coeff_sum_entire _ _ _ _ _
  simp_rw [fun t ↦ E t t,Subalgebra.coe_add,map_add,Pi.add_apply,E₀,E₁]
  rw [add_comm,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ ↦ (hu i).hasDerivAt.mul (hD (V i) j z)

/-- Every fixed input to the family of algebra maps has finite variation in each coefficient. -/
def VaryOperator (D : ℂ → entireSeries →ₐ[ℂ] entireSeries) : Prop :=
  ∀ F, VarySeries (fun t ↦ (D t F).val)

namespace VaryOperator

variable {D : ℂ → entireSeries →ₐ[ℂ] entireSeries}

/-- The derivative at zero of the varying algebra map, as a complex-linear operator on entire
series. -/
def delta (h : VaryOperator D) : entireSeries →ₗ[ℂ] entireSeries where
  toFun F := ⟨variation fun t ↦ (D t F).val,(h F).entire fun t ↦ (D t F).property⟩
  map_add' F G := by
    apply Subtype.ext
    ext j z
    rw [Subalgebra.coe_add,map_add,Pi.add_apply,coeff_variation]
    simp only [map_add,Subalgebra.coe_add,Pi.add_apply]
    exact ((h F).diff j z |>.fun_add ((h G).diff j z)).deriv
  map_smul' c F := by
    apply Subtype.ext
    ext j z
    simp only [RingHom.id_apply,map_smul,Subalgebra.coe_smul,coeff_variation]
    simp_rw [Algebra.smul_def,PowerSeries.algebraMap_apply,coeff_C_mul,Pi.mul_apply]
    exact ((h F).diff j z |>.const_mul c).deriv

theorem hasDeriv (h : VaryOperator D) (F : entireSeries) :
    SeriesDerivative (fun t ↦ (D t F).val) (h.delta F).val 0 := (h F).hasDeriv

theorem delta_poisson (h : VaryOperator D)
    (hp : ∀ t F G, D t (poissonBracket F G) = poissonBracket (D t F) (D t G))
    (F G : entireSeries) :
    h.delta (poissonBracket F G) =
      poissonBracket (h.delta F) (D 0 G) + poissonBracket (D 0 F) (h.delta G) := by
  apply Subtype.ext
  have he := h.hasDeriv (poissonBracket F G)
  simp_rw [hp,poissonBracket_apply] at he
  rw [Subalgebra.coe_add,poissonBracket_apply,poissonBracket_apply]
  exact he.unique ((h F).bracket (h G) (fun _ ↦ (D _ F).property) (fun _ ↦ (D _ G).property))

theorem delta_order (h : VaryOperator D)
    (ho : ∀ t m (F : entireSeries), JetEq m F.val 0 → JetEq (m+1) (D t F).val F.val)
    (m : ℕ) (F : entireSeries) (hf : JetEq m F.val 0) : JetEq (m+1) (h.delta F).val 0 := by
  intro j hj
  funext z
  have e := h.hasDeriv F j z
  simp_rw [fun t ↦ ho t m F hf j hj] at e
  rw [map_zero,Pi.zero_apply]
  exact e.unique (hasDerivAt_const _ _)

end VaryOperator

theorem filteredOperator_of_order (D : entireSeries →ₐ[ℂ] entireSeries)
    (ho : ∀ m (F : entireSeries), JetEq m F.val 0 → JetEq (m+1) (D F).val F.val) :
    FilteredOperator D := by
  intro m F G e
  have he : JetEq m (F-G).val 0 := by
    intro j hj
    rw [Subalgebra.coe_sub,map_sub,e j hj,sub_self,map_zero]
  have h := ((ho m (F-G) he).mono (Nat.le_succ m)).trans he
  intro j hj
  simpa only [map_sub,Subalgebra.coe_sub,map_zero,sub_eq_zero] using h j hj

variable {d : Data} {b : ℝ}

/-- Vertical transport from the infinite end of the Gaussian rectangle at the chosen irrational cut.
-/
def verticalOperator (hs : Irrational b) (y : ℝ) (h : Walls d) :
    entireSeries →ₐ[ℂ] entireSeries :=
  verticalHom (gaussian_smallTail (completion_spec h) hs) y

theorem varies_vertical (hs : Irrational b) (y : ℝ) (h ξ : Walls d) :
    VaryOperator (fun t : ℂ ↦ verticalOperator hs y (h+t • ξ)) := by
  intro F
  let B := fun t : ℂ ↦ (gaussianRectangle d (completion_spec (h+t • ξ))).verticalPath b
  have hv : Varies (fun t (r : ℝ × ℝ) ↦ (B t).field r.2) := by
    intro j
    exact (finiteVariation_gaussianVertical h ξ j).comp fun q : (ℝ × ℝ) × ℂ ↦ ((b,q.1.2),q.2)
  have he := Varies.transport (B := fun t (_ : ℝ) ↦ B t) (F := fun _ _ ↦ F)
    hv (Varies.const _) id (fun _ ↦ y)
  intro j
  exact (he j).limit (l := atTop) fun t z ↦
    point_vertical (gaussian_smallTail (completion_spec (h+t • ξ)) hs) y F j z

theorem varies_horizontal (h ξ : Walls d) (y a : ℝ) (F : entireSeries) :
    Varies (fun t r ↦ (transport ((gaussianRectangle d (completion_spec (h+t • ξ))).horizontalPath y)
      a r F).val) := by
  apply Varies.transport (B := fun t _ ↦
    (gaussianRectangle d (completion_spec (h+t • ξ))).horizontalPath y) (F := fun _ _ ↦ F)
      _ (Varies.const _) (fun _ ↦ a) id
  intro j
  exact (finiteVariation_gaussianHorizontal h ξ j).comp
    fun q : (ℝ × ℝ) × ℂ ↦ ((q.1.2,y),q.2)

end FormalNeighborhoods
