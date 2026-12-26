/- The two triples of variables of a split cubic in the standard projective space. -/
module
public import NcCubic.PaperEllipticForms
public import NcCubic.LiftingJets
public import NcCubic.LiftingChart

@[expose] public noncomputable section
namespace NcCubic.Paper.SplitLift
open MvPolynomial CategoryTheory AlgebraicGeometry
open Split (Forms Coord)
open ResidualZero (FixedSmooth)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 500000

abbrev Ind := Fin (5+1)
abbrev R := CubicPolynomial 6

variable (e : Coord ≃ Ind) {g : Forms} (hg : FixedSmooth g)

def xy (s : Fin 2) (i : Fin 3) : Ind := e (.inl (s,i))

theorem xy_inj (s : Fin 2) : Function.Injective (xy e s) :=
  e.injective.comp (Join.slot_inj s)

theorem cases_xy (j : Ind) : ∃ s i, xy e s i = j := by
  obtain ⟨(⟨s,i⟩|k),hj⟩ := e.surjective j
  · exact ⟨s,i,hj⟩
  · exact Fin.elim0 k

include hg

def term (s : Fin 2) : Lifting.Homogeneous 5 3 :=
  ⟨rename (xy e s) (g s), (Split.ternary_degree hg s).rename_isHomogeneous⟩

def sum : Lifting.Homogeneous 5 3 := term e hg 0 + term e hg 1

theorem sum_val : (sum e hg).val = rename e (Split.equation g) := by
  rw [Split.equation_eq, map_add]
  simp only [Split.term,rename_rename]
  rfl

theorem neq : (sum e hg).val ≠ 0 := by
  rw [sum_val,Ne,rename_eq_zero_iff_of_injective _ e.injective]
  exact (Split.prime hg).ne_zero

theorem isolated : HasIsolatedGradientZero (sum e hg).val := by
  rw [sum_val]
  intro x hx
  have hz : x ∘ e = 0 := by
    apply Split.isolated hg
    intro i
    have h := hx (e i)
    rwa [pderiv_rename e.injective,eval_rename] at h
  exact funext fun i => by
    obtain ⟨k,rfl⟩ := e.surjective i
    exact congrFun hz k

abbrev F := Lifting.polynomial (sum e hg)
abbrev G := Lifting.polynomial (term e hg 1)

theorem ne : F e hg ≠ 0 := by
  rw [F,map_ne_zero_iff _ Lifting.polynomial.injective]
  exact fun h => neq e hg (congrArg Subtype.val h)

end NcCubic.Paper.SplitLift
