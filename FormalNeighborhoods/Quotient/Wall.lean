module

public import FormalNeighborhoods.Quotient.Boundary
public import FormalNeighborhoods.Naturality.Pole.Transform

/-! The quotient of the standard action by the two periods. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open CategoryTheory TauCeti PowerSeries
variable {d : Data} {h : Walls d} {μ : ℝ} (s : HarmonicChart h μ)

namespace Quotient

theorem has_deck_coords (l : Lattice) {Z V : Series} (eZ : Entire Z) (eV : Entire V)
    (v : coeff 0 V = 0)
    (ez : Series.pull s.Z s.T Z = deckPull d l s.Z)
    (ev : Series.pull s.Z s.T V = deckPull d l s.T) :
    HasCoordinates (s.deckLift l) Z V := by
  have hc := Analytic.axisMorphism_hasCoordinates eZ eV v
  have hr : Realizes s s (Analytic.axisMorphism eZ eV v) (deckPull d l) :=
    Realizes.linear (f := d.shift l) (r := d.factor l) hc ez ev
  rw [(s.deckLift_spec l).unique hr]
  exact hc

/-- The deck isomorphism of the formal plane for the specified lattice element. -/
def deckIso (l : Lattice) : formalPlane ≅ formalPlane where
  hom := s.deckLift l
  inv := s.deckLift (-l)
  hom_inv_id := by rw [← s.deckLift_add,add_neg_cancel,s.deckLift_zero]
  inv_hom_id := by rw [← s.deckLift_add,neg_add_cancel,s.deckLift_zero]

theorem invariant_all {T : ℕ ⥤ ComplexAnalyticSpace.{0}} (f : formalPlane ⟶ T)
    (ha : s.deckLift (1,0) ≫ f = f) (hb : s.deckLift (0,1) ≫ f = f) (l : Lattice) :
    s.deckLift l ≫ f = f := by
  have aux (a : ℤ × ℤ) (ha : s.deckLift a ≫ f = f) (n : ℤ) :
      s.deckLift (n • a) ≫ f = f := by
    induction n using Int.induction_on with
    | zero => rw [zero_smul,s.deckLift_zero,Category.id_comp]
    | succ i ih => rw [add_smul,one_smul,s.deckLift_add,Category.assoc,ha,ih]
    | pred i ih =>
      have hn : s.deckLift (-a) ≫ f = f := by
        calc
          _ = s.deckLift (-a) ≫ s.deckLift a ≫ f := by rw [ha]
          _ = _ := by rw [← Category.assoc,← s.deckLift_add,neg_add_cancel,s.deckLift_zero,Category.id_comp]
      rw [sub_eq_add_neg,add_smul,neg_one_smul,s.deckLift_add,Category.assoc,hn,ih]
  have h₁ := aux (1,0) ha l.1
  have h₂ := aux (0,1) hb l.2
  have e : l.1 • ((1,0) : ℤ × ℤ) + l.2 • ((0,1) : ℤ × ℤ) = l := by ext <;> simp
  exact (congrArg (fun k ↦ s.deckLift k ≫ f) e.symm).trans
    (by rw [s.deckLift_add,Category.assoc,h₂,h₁])

/-- The standard wall quotient together with its cylinder marking and lattice cover. -/
def cylinder : Cylinder d (deckTower s).quotient where
  e := identification s
  p := (deckTower s).projection
  a := deckIso s (1,0)
  b := deckIso s (0,1)
  G := standardChart h μ
  first := has_deck_coords s _ (Entire.base.add (standardChart_isVolume h μ).1) Entire.X
    (by simp) s.first_coords.1 (by simpa using s.first_coords.2)
  second := has_deck_coords s _ (standardChart_regular h μ).1
    (Entire.X.mul (standardChart_regular h μ).2.1) (coeff_zero_X_mul _)
    s.second_coords.1 s.second_coords.2
  regular := standardChart_regular h μ
  leading := ⟨(standardChart_leading h μ).1,by
    rw [(standardChart_leading h μ).2]; exact d.factor_nonzero _⟩
  commute := by
    change s.deckLift _ ≫ s.deckLift _ = s.deckLift _ ≫ s.deckLift _
    rw [← s.deckLift_add,← s.deckLift_add, add_comm]
  boundary := identification_base s
  localIso m := ⟨(deckAction s m).localHomeo, (deckAction s m).toPresentation.π_stalk⟩
  invariant := ⟨(deckTower s).projection_invariant (1,0), (deckTower s).projection_invariant (0,1)⟩
  descent T f ha hb := (deckTower s).descent T f (invariant_all s f ha hb)

end Quotient

/-- Every wall datum at a fixed cut admits an analytic quotient presentation. -/
theorem exists_wall_quotient (h : Walls d) (μ : ℝ) :
    ∃ (Y : ℕ ⥤ ComplexAnalyticSpace.{0}) (P : Cylinder d Y),
      IsSmoothFormalSurface Y ∧ IsWallAction h μ P.G ∧
      PowerSeries.coeff 0 P.G.R = d.factor (0,1) ∧ P.G.IsVolume 1 := by
  obtain ⟨s,_⟩ := exists_harmonicChart h μ
  exact ⟨_,Quotient.cylinder s,Quotient.smooth s,standardChart_isWallAction h μ,
    (standardChart_leading h μ).2,standardChart_isVolume h μ⟩

end FormalNeighborhoods
