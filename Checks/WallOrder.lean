module

import Solution.FormalNeighborhoods

/-! Small checks of the slope window, the direction of the ordered product,
and the first potentially nonzero commutator. -/

noncomputable section

namespace FormalNeighborhoods.WallOrderChecks

open PowerSeries WallConstantTerm

example {d : Data} (h k : Walls d) (s : ℚ) (F : Series) (hF : Entire F) :
    rayFlow h s (rayFlow k s F) = rayFlow k s (rayFlow h s F) := by
  rw [← rayFlow_add h k s hF, ← rayFlow_add k h s hF, add_comm]

private theorem slopes_height_two (d : Data) :
    IsSlopeList d 0 2 ((List.range' 1 (2 * d.n)).map fun j : ℕ ↦ (j : ℚ) / 2) := by
  constructor
  · rw [List.pairwise_map]
    have hs : (List.range' 1 (2 * d.n)).Pairwise (· < ·) := List.pairwise_lt_range' 1
    apply hs.imp
    intro a b hab
    have h : (a : ℚ) < b := by exact_mod_cast hab
    linarith
  · intro s
    rw [List.mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨hj₁,hj₂⟩ := List.mem_range'_1.mp hj
      have hj₁' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have hj₂' : (j : ℝ) ≤ 2 * d.n := by exact_mod_cast (show j ≤ 2*d.n by omega)
      refine ⟨by push_cast; linarith, by push_cast; linarith,2,by decide,by decide,j,?_⟩
      push_cast
      ring
    · rintro ⟨hl,hu,m,hm,hm₂,p,hp⟩
      have h : m = 1 ∨ m = 2 := by omega
      have hq : (0 : ℚ) < s := by exact_mod_cast hl
      have hq' : s ≤ (d.n : ℚ) := by
        have hu' : (s : ℝ) ≤ (d.n : ℝ) := by simpa only [zero_add] using hu
        exact_mod_cast hu'
      obtain ⟨k,hk⟩ : ∃ k : ℤ, s*2 = (k : ℚ) := by
        rcases h with rfl | rfl
        · refine ⟨2*p,?_⟩
          push_cast
          push_cast at hp
          linarith
        · exact ⟨p,hp⟩
      have h₁ : 0 < k := by exact_mod_cast (show (0 : ℚ) < k by linarith)
      have h₂ : k ≤ 2 * (d.n : ℤ) := by
        exact_mod_cast (show (k : ℚ) ≤ 2*(d.n : ℚ) by linarith)
      refine ⟨k.toNat,List.mem_range'_1.mpr (by omega),?_⟩
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h₁.le]
      linarith

theorem slopes_two {d : Data} (hn : d.n = 2) :
    chosenSlopes d 0 2 = [1/2,1,3/2,2] := by
  have h := (chosenSlopes_spec d 0 2).eq (slopes_height_two d)
  rw [hn] at h
  simpa only [show List.range' 1 (2*2) = [1,2,3,4] from rfl, List.map_cons, List.map_nil,
    Nat.cast_ofNat, Nat.cast_one, show (2 : ℚ)/2 = 1 by norm_num,
    show (4 : ℚ)/2 = 2 by norm_num] using h

theorem slopes_three {d : Data} (hn : d.n = 3) :
    chosenSlopes d 0 2 = [1/2,1,3/2,2,5/2,3] := by
  have h := (chosenSlopes_spec d 0 2).eq (slopes_height_two d)
  rw [hn] at h
  simpa only [show List.range' 1 (2*3) = [1,2,3,4,5,6] from rfl, List.map_cons, List.map_nil,
    Nat.cast_ofNat, Nat.cast_one, show (2 : ℚ)/2 = 1 by norm_num,
    show (4 : ℚ)/2 = 2 by norm_num, show (6 : ℚ)/2 = 3 by norm_num] using h

private theorem entire_bracket {H F : Series} (eH : Entire H) (eF : Entire F) :
    Entire (bracket H F) :=
  hamiltonianDerivation_apply ⟨H,eH⟩ ⟨F,eF⟩ ▸
    (hamiltonianDerivation ⟨H,eH⟩ ⟨F,eF⟩).property

private theorem bracket_add_right {H F G : Series} (eH : Entire H) (eF : Entire F)
    (eG : Entire G) :
    bracket H (F+G) = bracket H F + bracket H G := by
  let D := hamiltonianDerivation (⟨H,eH⟩ : entireSeries)
  have he := congrArg Subtype.val (map_add D ⟨F,eF⟩ ⟨G,eG⟩)
  simpa only [D,Subalgebra.coe_add,hamiltonianDerivation_apply] using he

private theorem bracket_jacobi {H K F : Series} (eH : Entire H) (eK : Entire K)
    (eF : Entire F) :
    bracket H (bracket K F) = bracket (bracket H K) F + bracket K (bracket H F) := by
  have he := congrArg Subtype.val (hamiltonian_jacobi ⟨H,eH⟩ ⟨K,eK⟩ ⟨F,eF⟩)
  simpa only [Subalgebra.coe_add,hamiltonianDerivation_apply] using he

private theorem flow_coeff_two (H F : Series) (z : ℂ) :
    coeff 2 (hamiltonFlow H F) z =
      coeff 2 F z + coeff 2 (bracket H F) z + coeff 2 (bracket H (bracket H F)) z / 2 := by
  rw [hamiltonFlow, coeff_mk, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  norm_num [Function.iterate_succ_apply']

private theorem flow_after_flow_coeff_two {H K F : Series} (eH : Entire H) (eK : Entire K)
    (eF : Entire F) (hH : JetEq 1 H 0) (hK : JetEq 1 K 0) (z : ℂ) :
    coeff 2 (hamiltonFlow H (hamiltonFlow K F)) z =
      coeff 2 F z + coeff 2 (bracket K F) z + coeff 2 (bracket K (bracket K F)) z / 2 +
      coeff 2 (bracket H F) z + coeff 2 (bracket H (bracket K F)) z +
      coeff 2 (bracket H (bracket H F)) z / 2 := by
  have eKF := entire_flow eK eF hK
  have hF : JetEq 0 F 0 := fun _ hj ↦ (Nat.not_lt_zero _ hj).elim
  have hLin : JetEq 2 (hamiltonFlow K F) (F + bracket K F) := flow_leading (by decide) hK hF
  have hFirst := bracket_right_raises_congruence eH eKF (eF.add (entire_bracket eK eF)) hH hLin
  have hId : JetEq 1 (hamiltonFlow K F) F := by
    apply (hLin.mono (by decide : 1 ≤ 2)).trans
    intro j hj
    rw [map_add, bracket_order hK hF j hj, map_zero, add_zero]
  have hSecond := bracket_right_raises_congruence eH (entire_bracket eH eKF) (entire_bracket eH eF)
    hH (bracket_right_raises_congruence eH eKF eF hH hId)
  rw [flow_coeff_two, flow_coeff_two, hFirst 2 (by decide), hSecond 2 (by decide),
    bracket_add_right eH eF (entire_bracket eK eF), map_add, Pi.add_apply]
  ring

/-- At height two, swapping the flows subtracts precisely the mixed Lie term. -/
theorem swap_coeff_two {H K F : Series} (eH : Entire H) (eK : Entire K) (eF : Entire F)
    (hH : JetEq 1 H 0) (hK : JetEq 1 K 0) (z : ℂ) :
    coeff 2 (hamiltonFlow H (hamiltonFlow K F)) z -
      coeff 2 (hamiltonFlow K (hamiltonFlow H F)) z = coeff 2 (bracket (bracket H K) F) z := by
  rw [flow_after_flow_coeff_two eH eK eF hH hK, flow_after_flow_coeff_two eK eH eF hK hH,
    bracket_jacobi eH eK eF, map_add, Pi.add_apply]
  ring

example : bracket (wallMonomial 1 1) (wallMonomial 2 1) = -wallMonomial 3 2 := by
  rw [bracket_monomial]
  norm_num
  rw [show (fun _ : ℂ ↦ (-1 : ℂ)) = -1 from rfl, map_neg, map_one, neg_one_mul]

private def testWalls (d : Data) : Walls d :=
  fun m i ↦ if m = 1 ∧ (i.val = 1 ∨ i.val = 2 % d.n) then 1 else 0

private theorem test_wall_height_one (d : Data) (s : ℚ) :
    wall (testWalls d) s = monomial 1 (coeff 1 (wall (testWalls d) s)) := by
  apply PowerSeries.ext
  intro m
  rw [coeff_monomial]
  by_cases hm : m = 1
  · simp [hm]
  · rw [ite_eq_right hm]
    funext z
    rw [wall, coeff_mk]
    dsimp only
    split
    · unfold Walls.entry testWalls
      split <;> simp [hm]
    · rfl

private theorem test_wall_odd (d : Data) (p : ℤ) (hp : p % 2 = 1) :
    wall (testWalls d) ((p : ℚ)/2) = 0 := by
  rw [test_wall_height_one]
  have he : coeff 1 (wall (testWalls d) ((p : ℚ)/2)) = 0 := by
    funext z
    rw [wall, coeff_mk]
    dsimp only
    simp only [Nat.cast_one, mul_one]
    split
    · rename_i h
      have he : 2 * ⌊(p : ℚ)/2⌋ = p := by
        exact_mod_cast (show 2*((⌊(p : ℚ)/2⌋ : ℤ) : ℚ) = (p : ℚ) by linarith [h.2])
      omega
    · rfl
  rw [he,map_zero]

private def gaussian (d : Data) (p : ℤ) : ℂ :=
  Complex.exp (-kappa * (d.τ * (p : ℂ)^2 / (2 * d.n)))

private theorem test_wall_integer (d : Data) (p : ℕ) :
    wall (testWalls d) (p : ℚ) =
      (if p % d.n = 1 ∨ p % d.n = 2 % d.n then gaussian d p else 0) • wallMonomial p 1 := by
  rw [test_wall_height_one]
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply]
  apply PowerSeries.ext
  intro m
  funext z
  by_cases hm : m = 1
  · subst m
    simp only [coeff_monomial, ite_true, wallMonomial, coeff_C_mul, Pi.mul_apply]
    rw [wall, coeff_mk]
    simp only [Nat.cast_one, mul_one, Int.floor_natCast, Int.cast_natCast, Nat.one_pos, and_self,
      ite_true]
    unfold Walls.entry
    simp only [Nat.mul_one, ← Int.natCast_emod, Int.toNat_natCast]
    rw [dite_eq_left (Nat.mod_lt p d.hn)]
    dsimp only [testWalls]
    by_cases h : p % d.n = 1 ∨ p % d.n = 2 % d.n
    · simp only [h, and_self, ite_true, one_mul, gaussian, Pi.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, Int.cast_natCast]
      rw [← Complex.exp_add]
      congr 1
      ring
    · simp [h]
  · simp [wallMonomial, coeff_monomial, coeff_C_mul, hm]

private theorem rayFlow_of_zero {d : Data} {h : Walls d} {s : ℚ} (hs : wall h s = 0)
    (F : Series) : rayFlow h s F = F := by
  rw [rayFlow_eq_flow, hs]
  have hd : dz (0 : Series) = 0 := by
    ext j z
    simp only [coeff_dz, map_zero]
    exact deriv_const z 0
  have hb (G : Series) : bracket 0 G = 0 := by
    simp [bracket,hd,euler]
  ext j z
  simp only [hamiltonFlow, coeff_mk]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    simp [Function.iterate_succ_apply', hb]
  · simp

private theorem test_wallProduct_two {d : Data} (hn : d.n = 2) (F : Series) :
    wallProduct (testWalls d) (chosenSlopes d 0 2) F =
      rayFlow (testWalls d) 1 (rayFlow (testWalls d) 2 F) := by
  rw [slopes_two hn]
  change rayFlow (testWalls d) (1/2)
    (rayFlow (testWalls d) 1 (rayFlow (testWalls d) (3/2) (rayFlow (testWalls d) 2 F))) = _
  have h₁ : wall (testWalls d) (1/2) = 0 := by simpa using test_wall_odd d 1 (by decide)
  have h₃ : wall (testWalls d) (3/2) = 0 := by simpa using test_wall_odd d 3 (by decide)
  rw [rayFlow_of_zero h₁, rayFlow_of_zero h₃]

private theorem test_wallProduct_three {d : Data} (hn : d.n = 3) (F : Series) :
    wallProduct (testWalls d) (chosenSlopes d 0 2) F =
      rayFlow (testWalls d) 1 (rayFlow (testWalls d) 2 F) := by
  rw [slopes_three hn]
  change rayFlow (testWalls d) (1/2) (rayFlow (testWalls d) 1 (rayFlow (testWalls d) (3/2)
    (rayFlow (testWalls d) 2 (rayFlow (testWalls d) (5/2) (rayFlow (testWalls d) 3 F))))) = _
  have h₁ : wall (testWalls d) (1/2) = 0 := by simpa using test_wall_odd d 1 (by decide)
  have h₃' : wall (testWalls d) (3/2) = 0 := by simpa using test_wall_odd d 3 (by decide)
  have h₅ : wall (testWalls d) (5/2) = 0 := by simpa using test_wall_odd d 5 (by decide)
  rw [rayFlow_of_zero h₁, rayFlow_of_zero h₃', rayFlow_of_zero h₅]
  have h₃ : wall (testWalls d) 3 = 0 := by
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) from rfl, test_wall_integer, hn]
    norm_num
  rw [rayFlow_of_zero h₃]

private theorem entire_monomial (p : ℤ) (a : ℕ) : Entire (wallMonomial p a) := by
  intro j z
  rw [wallMonomial,coeff_monomial]
  split
  · fun_prop
  · exact analyticAt_const

private theorem bracket_smul {H K : Series} (eH : Entire H) (eK : Entire K) (u v : ℂ) :
    bracket (u • H) (v • K) = (u*v) • bracket H K := by
  let h : entireSeries := ⟨H,eH⟩
  let k : entireSeries := ⟨K,eK⟩
  have he : poissonBracket (u • h) (v • k) = (u*v) • poissonBracket h k := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm v u]
  simpa only [poissonBracket_apply, Subalgebra.coe_smul, h, k] using congrArg Subtype.val he

private theorem bracket_smul_first {H K : Series} (eH : Entire H) (eK : Entire K) (u : ℂ) :
    bracket (u • H) K = u • bracket H K := by
  simpa only [one_smul,mul_one] using bracket_smul eH eK u 1

private theorem bracket_testWall (d : Data) (hn : d.n = 2 ∨ d.n = 3) :
    bracket (bracket (wall (testWalls d) 1) (wall (testWalls d) 2)) (wallMonomial 1 0) =
      (2 * gaussian d 1 * gaussian d 2) • wallMonomial 4 2 := by
  have h₁ : wall (testWalls d) 1 = gaussian d 1 • wallMonomial 1 1 := by
    rw [show (1 : ℚ) = ((1 : ℕ) : ℚ) from rfl, test_wall_integer]
    rcases hn with hn | hn <;> norm_num [hn]
  have h₂ : wall (testWalls d) 2 = gaussian d 2 • wallMonomial 2 1 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) from rfl, test_wall_integer]
    norm_num
  have h₁₂ : bracket (wallMonomial 1 1) (wallMonomial 2 1) =
      (-1 : ℂ) • wallMonomial 3 2 := by
    rw [bracket_monomial, Algebra.smul_def, PowerSeries.algebraMap_apply]
    norm_num
    rw [show (fun _ : ℂ ↦ (-1 : ℂ)) = -1 from rfl, map_neg, map_one, neg_one_mul]
  have h₃₁ : bracket (wallMonomial 3 2) (wallMonomial 1 0) =
      (-2 : ℂ) • wallMonomial 4 2 := by
    rw [bracket_monomial, Algebra.smul_def, PowerSeries.algebraMap_apply]
    norm_num
    rw [show (fun _ : ℂ ↦ (-2 : ℂ)) = -(algebraMap ℂ (ℂ → ℂ)) 2 from by ext z; simp,
      map_neg, neg_mul]
  rw [h₁,h₂,bracket_smul (entire_monomial _ _) (entire_monomial _ _),
    h₁₂, smul_smul, bracket_smul_first (entire_monomial _ _) (entire_monomial _ _),
    h₃₁, smul_smul]
  congr 1
  ring

private theorem test_swap_coeff_two (d : Data) (hn : d.n = 2 ∨ d.n = 3) :
    coeff 2 (rayFlow (testWalls d) 1 (rayFlow (testWalls d) 2 (wallMonomial 1 0))) 0 -
      coeff 2 (rayFlow (testWalls d) 2 (rayFlow (testWalls d) 1 (wallMonomial 1 0))) 0 =
        2 * gaussian d 1 * gaussian d 2 := by
  simp only [rayFlow_eq_flow]
  rw [swap_coeff_two (entire_wall _ _) (entire_wall _ _) (entire_monomial _ _)
    (wall_positive _ _) (wall_positive _ _), bracket_testWall d hn, Algebra.smul_def,
    PowerSeries.algebraMap_apply, coeff_C_mul, wallMonomial, coeff_monomial]
  simp

/-- In degree two, the increasing slope order fixes the sign of the mixed term. -/
theorem order_two_height_two {d : Data} (hn : d.n = 2) :
    coeff 2 (wallProduct (testWalls d) (chosenSlopes d 0 2) (wallMonomial 1 0)) 0 -
      coeff 2 (wallProduct (testWalls d) [2,1] (wallMonomial 1 0)) 0 =
        2 * gaussian d 1 * gaussian d 2 := by
  rw [test_wallProduct_two hn]
  exact test_swap_coeff_two d (Or.inl hn)

/-- Degree three has two extra slopes in the window, with zero factors for
this wall sequence. The surviving order gives the same mixed-term sign. -/
theorem order_three_height_two {d : Data} (hn : d.n = 3) :
    coeff 2 (wallProduct (testWalls d) (chosenSlopes d 0 2) (wallMonomial 1 0)) 0 -
      coeff 2 (wallProduct (testWalls d) [2,1] (wallMonomial 1 0)) 0 =
        2 * gaussian d 1 * gaussian d 2 := by
  rw [test_wallProduct_three hn]
  exact test_swap_coeff_two d (Or.inr hn)

example (d : Data) : 2 * gaussian d 1 * gaussian d 2 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

end FormalNeighborhoods.WallOrderChecks
