/- Finite type over the base of the actual quotient stacks.
The construction is independent of the choice of small algebraic model. -/
module
public import NcCubic.PaperAutStack
public import NcCubic.PaperFixedQuotient
public import NcCubic.StackQuotientRelativeAtlas
public import NcCubic.StackQuotientRelativePair

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack Stacks.Groupoids

namespace NcCubic.Paper.AutStack
open StackQuotient SchemeOrbit RelativeScheme

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : BigFppfSite.{0}}

theorem finiteType_of_quotient {S : Scheme.{0}} {G : GroupoidScheme S} (H : Suitable C G)
    (X : AlgebraicStacks.{0,0} C S H.base)
    (e : StacksRepresentableCFG.EquivalenceOver H.quotient.p X.val.val.p)
    (hs : Smooth G.source.left)
    (hf : LocallyOfFiniteType G.objects.hom ∧ QuasiCompact G.objects.hom) :
    AlgebraicStacks.IsFiniteType C S H.base (structureMorphism C S H.base X) :=
  finiteType_of_yoneda C S H.base X H.objectSite (Charts.atlas H (X := X.val) e)
    (Charts.atlas_smooth H e X.property hs) (Charts.atlas_surjective_objects H e X.property)
    hf.1 hf.2

variable {N : ℕ}

theorem finiteType_fixed (F : Family.Equation N ℂ) (hN : 0 < N)
    (H : Suitable C (ProjectiveAut.presentation F hN))
    (X : AlgebraicStacks.{0,0} C Base H.base)
    (e : StacksRepresentableCFG.EquivalenceOver H.quotient.p X.val.val.p) :
    AlgebraicStacks.IsFiniteType C Base H.base (structureMorphism C Base H.base X) := by
  have := ProjectiveAut.etale_source F hN
  exact finiteType_of_quotient H X e inferInstance (ProjectiveAut.finite_type F hN)

variable [NeZero N] (hN : 0 < N)

theorem finiteType_cubic (H : Suitable C (cubicPresentation hN))
    (X : AlgebraicStacks.{0,0} C Base H.base)
    (e : StacksRepresentableCFG.EquivalenceOver H.quotient.p X.val.val.p) :
    AlgebraicStacks.IsFiniteType C Base H.base (structureMorphism C Base H.base X) :=
  finiteType_of_quotient H X e (source_smooth hN (action hN)) (finite_cubic hN).1

theorem finiteType_pair (H : Suitable C (pairPresentation hN))
    (X : AlgebraicStacks.{0,0} C Base H.base)
    (e : StacksRepresentableCFG.EquivalenceOver H.quotient.p X.val.val.p) :
    AlgebraicStacks.IsFiniteType C Base H.base (structureMorphism C Base H.base X) :=
  finiteType_of_quotient H X e (source_smooth hN (pairAction hN)) (finite_pair hN).1

end NcCubic.Paper.AutStack
