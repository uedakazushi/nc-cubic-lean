/- The weighted and projective presentations give equivalent
quotient stacks on any common big fppf site. -/
module
public import NcCubic.PaperRelativePGLCartesian
public import NcCubic.PaperRelativePGLEquivalence
public import NcCubic.PaperRelativePGLSite
public import NcCubic.PolarRelativeFullStack

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme StackQuotient
open AlgebraicGeometry.Stack RelativeFibre
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N]
  {U V : Over Base} {a : PointAction (RelativeGroup.object N) U}
  {p : U ⟶ V} (D : Framing a p)

theorem Framing.stack_equivalence (h : Suitable C a.groupoid)
    (k : Suitable C D.action.groupoid) :
    Nonempty (CategoryTheory.Functor.IsEquivalenceOver (quotientStack h.realization).p
      (quotientStack k.realization).p (stackMap h k D.comparison.hom).toFunctor) :=
  equivalence_of_cover (realize h k D.comparison.hom)
    (unique_sections h k D.fullyFaithful)
    (D.splits.locally_surjective h.base h.objects k.objects)

end NcCubic.Paper.RelativePGL
