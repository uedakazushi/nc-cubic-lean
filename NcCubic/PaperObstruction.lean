/- A-v66, cor:pg-split-lifting-obstruction. -/
module
public import NcCubic.SplitLiftOrder
public import NcCubic.SplitLiftPair
public import NcCubic.LiftingEvaluation

@[expose] public noncomputable section
namespace NcCubic.Paper.SplitLift
open AlgebraicGeometry
open Split (Forms Coord)
open ResidualZero (FixedSmooth)
open Lifting (onSections polynomial restriction Vanishes Solution delta)
attribute [local instance] Lifting.secAlg smooth centre_smooth
set_option maxHeartbeats 700000

variable (e : Coord ≃ Ind) {g : Forms} (hg : FixedSmooth g)

def sectionG : onSections (I e hg) (F e hg) 3 :=
  ⟨restriction (F e hg) (G e hg),triple e hg⟩

def obstructionClass : Lifting.Classes (I e hg) :=
  delta (positive e hg) (q := 2) (by decide) (ne e hg) (inside e hg) (sectionG e hg)

theorem value :
    coordinates e hg (obstructionClass e hg) = nonDiagonal := by
  obtain ⟨t,ht⟩ := Solution.exists_of_along (ne e hg) (inside e hg)
    (q := 2) (h := G e hg) (triple e hg)
  have hf := Lifting.liftClass_eq (positive e hg) (q := 2) (by decide) (ne e hg) (inside e hg)
    (sectionG e hg) rfl ht
  change obstructionClass e hg = Lifting.classOf (I e hg)
    (Lifting.valuesEquiv (I e hg) 2 (by decide) (positive e hg) t) at hf
  rw [hf,coordinates_mk]
  apply congrArg diag.mkQ
  funext s
  obtain ⟨x⟩ := (inferInstance : Nonempty (curve hg s))
  obtain ⟨i,hi⟩ := on_axis e hg x
  rw [pair_pt e hg _ s x]
  have hx := pt_immersion e hg s x
  rw [← hx] at hi
  have hv := Solution.evaluate (ne e hg) (inside e hg) (positive e hg) (by decide)
    ht (xy e s i) (pt e hg s x) hi (number s) (correction e hg s i)
  exact hv.trans (by rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl <;> simp [number])

theorem nonzero : obstructionClass e hg ≠ 0 := by
  intro h
  apply distinct
  rw [← value e hg,h,map_zero]

theorem no_lift : ¬ ∃ p : Lifting.Homogeneous 5 3,
    Vanishes (I e hg) 3 (polynomial p) ∧
      restriction (F e hg) (polynomial p) = restriction (F e hg) (G e hg) := by
  rintro ⟨p,hp,he⟩
  apply nonzero e hg
  exact (Lifting.exact_lift (ne e hg) (inside e hg) (positive e hg)
    (q := 2) (by decide) (sectionG e hg)).mpr ⟨⟨polynomial p,hp⟩,Subtype.ext he⟩

end NcCubic.Paper.SplitLift

namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SplitLift

/-- Every indexing of the two coordinate triples is allowed. The centre is
the disjoint union of the two plane cubics over the ambient space. -/
def ObstructionStatement : Prop :=
  ∀ (e : Split.Coord ≃ Ind) (g : Split.Forms) (hg : ResidualZero.FixedSmooth g),
    (∃ u : (∐ curve hg) ≅ (I e hg).subscheme,
      u.hom ≫ (I e hg).subschemeι = Sigma.desc (immersion e hg)) ∧
    Lifting.Inside (I e hg) (F e hg) ∧
    Lifting.Along (I e hg) (F e hg) 3 (Lifting.restriction (F e hg) (G e hg)) ∧
    coordinates e hg (obstructionClass e hg) = diag.mkQ ![0,1] ∧
    obstructionClass e hg ≠ 0 ∧
    ¬ ∃ p : Lifting.Homogeneous 5 3, Lifting.Vanishes (I e hg) 3 (Lifting.polynomial p) ∧
      Lifting.restriction (F e hg) (Lifting.polynomial p) = Lifting.restriction (F e hg) (G e hg)

theorem obstruction : ObstructionStatement := by
  intro e g hg
  exact ⟨centre_iso e hg,inside e hg,triple e hg,value e hg,nonzero e hg,no_lift e hg⟩

end NcCubic.Paper
