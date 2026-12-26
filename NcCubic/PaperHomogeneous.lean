/- A-v66, thm:homogeneous-poisson. Algebraic proof by differentiating
an orbit and using a finite-dimensional space of global derivations. -/
module
public import NcCubic.PaperHomogeneousGroup
public import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory Geometry VectorFields
open Stacks.AlgebraicGeometry.ProjPolyChart
open Stacks.ProjCoherentCohomologyFinite
attribute [local instance] MvPolynomial.gradedAlgebra fieldScalars HasDerivedCategory.standard
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace Homogeneous
variable {X : Scheme} (f : X ⟶ Base) [Smooth f] [ConnectedSpace X]

theorem projective_fields (hp : Projective f) (hdim : 2 ≤ topologicalKrullDim X) :
    IsIntegral X ∧ FiniteDimensional ℂ (Fields f) := by
  obtain ⟨n,i,hi,he⟩ := hp
  have hn := embedding_dimension i hdim
  cases n with
  | zero => omega
  | succ m =>
    have : IsProper (projToSpecCoeff ℂ (m+1)) := isProper_projToSpecCoeff ℂ (m+1)
    apply transfer f (projToSpecCoeff ℂ (m+1)) i he
    intro F hF
    exact finite_zero _ F (forall_moduleFinite_cohomology_projectiveSpace ℂ m F hF 0)

/-- A transitive finite-type family on complex points already suffices. -/
theorem of_family (hp : Projective f) (ht : IsHomogeneous f)
    (hdim : 2 ≤ topologicalKrullDim X) : HasPoisson f := by
  obtain ⟨hX,hfin⟩ := projective_fields f hp hdim
  exact produce f ht hdim

/-- If transitivity holds over all algebraically closed extensions, a
parameter scheme locally of finite type suffices. -/
theorem of_geometric (hp : Projective f) (ht : GeometricallyTransitive f)
    (hdim : 2 ≤ topologicalKrullDim X) : HasPoisson f := by
  obtain ⟨hX,hfin⟩ := projective_fields f hp hdim
  exact produce_geometric f ht hdim

end Homogeneous

/-- Every smooth connected projective complex variety of dimension at
least two with a transitive algebraic group action admits a nonzero
regular Poisson bivector. -/
def HomogeneousStatement : Prop :=
  ∀ {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ)) [Smooth f] [ConnectedSpace X],
    Homogeneous.Projective f → Homogeneous.GroupHomogeneous f →
    2 ≤ topologicalKrullDim X → HasPoisson f

theorem homogeneous : HomogeneousStatement := by
  intro X f _ _ hp ht hdim
  exact Homogeneous.of_family f hp ht.isHomogeneous hdim

end NcCubic.Paper
