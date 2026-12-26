/- A-v66, Section pg-poisson-stacks, equations pg-relative-pois-bundle
and pg-relative-pois-space. -/
module
public import NcCubic.PaperFamilySchemeLaw
public import NcCubic.PaperFamilyActionLaw
public import NcCubic.PaperFamilyAffineLaw

@[expose] public noncomputable section
namespace NcCubic.Paper
open Family
universe u v

/-- The global closed immersion over the smooth open of projective
cubic space, its affine charts and their transition laws, and the
relative representation and Jacobi theorems over arbitrary affine
test bases. The tensor-product comparisons are on the actual chart
rings, the module of global biderivations and the Jacobi algebra.
The projective action is specified in local GL lifts and is independent
of those lifts, with its pullback on the defining equations. -/
def FamilyStatement : Prop :=
  ∀ (N : ℕ) (hN : 5 ≤ N),
    SchemeLaw N ∧
    (∀ (R : Type) [CommRing R] [Algebra ℂ R], ChartLaw (N := N) R) ∧
    ∀ (A : Type u) [CommRing A] [Algebra ℂ A],
      ActionLaw N A ∧
      (∀ (B : Type v) [CommRing B] (f : A →+* B), ActionBaseLaw N f) ∧
      ∀ F : Equation N A,
        SectionLaw hN F ∧
        ∀ (B : Type v) [CommRing B] [Algebra ℂ B] [Algebra A B], BaseChangeLaw hN F B

theorem family : FamilyStatement.{u,v} :=
  fun N hN => ⟨scheme_law N,fun R _ _ => chart_law R hN,
    fun A _ _ => ⟨action_law N A,fun _ _ => actionBase_law N,
      fun F => ⟨section_law hN F,fun B _ _ _ => baseChange_law hN F B⟩⟩⟩

end NcCubic.Paper
