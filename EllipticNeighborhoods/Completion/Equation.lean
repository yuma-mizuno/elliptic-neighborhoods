module

public import EllipticNeighborhoods.Walls.Standard
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Sections

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter PowerSeries TopologicalSpace
open scoped Topology ContDiff ComplexConjugate Manifold

variable {d : Data}

/-! ## 5. 補完とテータ係数 -/

/-- Tau Ceti の基底の j 番目の Fourier 係数は 1。ここでは q^(j²/(2nm))。 -/
def sigma (d : Data) (m : ℕ) (j : Fin (d.n*m)) : TauCeti.thetaSections (d.n*m) d.τ 0 0 :=
  Complex.exp (kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * m)) •
    TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt j.isLt) d.hτ 0 0 j

/-- テータ切断の積行列。積を Tau Ceti の基底に展開し、出力側の規格化を戻す。 -/
def productCoeff (d : Data) (a b : ℕ) (i : Fin (d.n*a)) (j : Fin (d.n*b))
    (k : Fin (d.n*(a+b))) : ℂ :=
  let f := sigma d a i
  let g := sigma d b j
  let fg : TauCeti.thetaSections (d.n*(a+b)) d.τ 0 0 :=
    ⟨fun z ↦ f.val z * g.val z, by
      simpa only [Nat.mul_add, add_zero] using TauCeti.mul_mem_thetaSections f.property g.property⟩
  let B := TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt k.isLt) d.hτ 0 0
  B.repr fg k / Complex.exp (kappa * d.τ * (k.val : ℂ)^2 / (2 * d.n * ((a : ℂ) + b)))

/-- M*(u) は周期 conj u での切断の積行列を複素共役して得る。 -/
def anomaly (d : Data) (u : ℂ) (ξ : Walls d) (m : ℕ) (k : Fin (d.n*m)) : ℂ :=
  if hu : u.im < 0 then
    let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
    let Y := (d.τ - u) / (2 * Complex.I)
    let rootY := Complex.exp (Complex.log Y / 2)
    (Real.sqrt (2 * d.n) : ℂ) / (32 * Real.pi * Complex.I * Y * rootY) *
      ∑ a : Fin m,
        let b := m-a.val
        let r : Fin (d.n*(a.val+b)) := k.cast (by rw [Nat.add_sub_of_le a.isLt.le])
        (Real.sqrt ((m : ℝ) * a.val * b) : ℂ) *
          ∑ i : Fin (d.n*a.val), ∑ j : Fin (d.n*b),
            conj (productCoeff e a.val b i j r) * ξ a.val i * ξ b j
  else 0

/-- 下半平面の外では等号のために零延長する。anomaly の a=0 は空和。
方程式は下半平面全体で、初期条件は Im u → −∞ のフィルターで課す。 -/
structure IsCompletion (h : Walls d) (H : ℂ → Walls d) : Prop where
  outside : ∀ u, 0 ≤ u.im → H u = 0
  equation : ∀ m k u, u.im < 0 →
    HasDerivAt (fun w ↦ H w m k) (anomaly d u (H u) m k) u
  initial : ∀ m k, Tendsto (fun u ↦ H u m k)
    (comap (fun u : ℂ ↦ u.im) atBot) (𝓝 (h m k))

/-- w^m = frame d m z * v^m。 -/
def frame (d : Data) (m : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (kappa / 2 * d.n * m * d.τ * (d.s z : ℂ)^2)

def eta (d : Data) (m : ℕ) (j : Fin (d.n*m)) (z : ℂ) : ℂ :=
  (Real.sqrt (2 * d.n * m * d.τ.im) : ℂ) *
    conj (frame d m z * (sigma d m j).val z)

/-- 正則枠 v での公式。w からの変換を明示する。 -/
def thetaPotential (ξ : Walls d) : Series :=
  PowerSeries.mk fun m z ↦ -kappa⁻¹ * frame d m z *
    ∑ j : Fin (d.n*m), ξ m j * eta d m j z

def HasFormula (A : Series) (h : Walls d) : Prop :=
  ∃ H : ℂ → Walls d, IsCompletion h H ∧
    (∀ H', IsCompletion h H' → H' = H) ∧ A = thetaPotential (H (conj d.τ))

/-- M*(u) の級数の p 番目の項。もう一つの添字は k-p。 -/
def starTerm (d : Data) (u : ℂ) (a b : ℕ) (i : Fin (d.n*a)) (j : Fin (d.n*b))
    (k p : ℤ) : ℂ :=
  if p % (↑(d.n*a) : ℤ) = i.val ∧ (k-p) % (↑(d.n*b) : ℤ) = j.val then
    Complex.exp (-kappa * u * (((a : ℂ) + b) * p - a * (k : ℂ))^2 /
      (2 * d.n * a * b * ((a : ℂ) + b)))
  else 0

/-- A1 で証明する積行列の計算式。 -/
def ProductFormula (d : Data) : Prop :=
  ∀ (u : ℂ) (hu : u.im < 0) (a b : ℕ) (i : Fin (d.n*a)) (j : Fin (d.n*b))
      (k : Fin (d.n*(a+b))),
    let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
    HasSum (starTerm d u a b i j k.val) (conj (productCoeff e a b i j k))

/-- 加法的被覆上の Tate テータ基底の各項。 -/
def thetaTerm (d : Data) (m : ℕ) (j : Fin (d.n*m)) (z : ℂ) (p : ℤ) : ℂ :=
  if p % (↑(d.n*m) : ℤ) = j.val then
    Complex.exp (kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * z))
  else 0

theorem frame_metric (d : Data) (m : ℕ) (z : ℂ) :
    ‖frame d m z‖ ^ 2 = TauCeti.thetaMetric (d.n * (m : ℤ)) d.τ z := by
  rw [frame, Complex.norm_exp, sq, ← Real.exp_add, TauCeti.thetaMetric_def]
  congr 1
  simp [kappa, Data.s, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, pow_two]
  have hy := d.hτ.ne'
  field_simp
  ring

theorem coeff_zero_thetaPotential (h : Walls d) : coeff 0 (thetaPotential h) = 0 := by
  ext z
  simp [thetaPotential]

theorem anomaly_one (u : ℂ) (h : Walls d) (k : Fin (d.n*1)) :
    anomaly d u h 1 k = 0 := by
  simp [anomaly]

end EllipticNeighborhoods
