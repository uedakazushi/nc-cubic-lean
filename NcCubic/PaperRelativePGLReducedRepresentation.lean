/- Representability passes from the induced inclusions on algebraic models
to the actual inclusion of stackifications. The only general result
needed about algebraic stacks for this step is Stacks 04Y5. -/
module
public import NcCubic.PaperRelativePGLReducedModelImage

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open AlgebraicGeometry.Stack RelativeFibre Stacks.Groupoids AutStack
attribute [local instance] StackQuotient.Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {C : BigFppfSite.{0}} {G H : GroupoidScheme Base}
    (v : Suitable C G) (w : Suitable C H) (f : G.Hom H)

def FaithfulCriterion (hB : C.Contains Base) : Prop :=
  ∀ {X Y : AlgebraicStacks.{0,0} C Base hB} (p : X ⟶ Y),
    (CatFiberedInGroupoids.homFunctor p.hom).Faithful →
    Stack.IsRepresentableByAlgebraicSpaces C Base hB p.hom.hom

def Represented : Prop :=
  Stack.IsRepresentableByAlgebraicSpaces C Base v.base (stackMap v w f) ∧
    ∀ (a : AlgebraicModel v) (b : AlgebraicModel w),
      Stack.IsRepresentableByAlgebraicSpaces C Base v.base (leg v w f a b).hom.hom

theorem represented (h : FaithfulCriterion v.base)
    (hv : v.HasModel) (hw : w.HasModel) (hf : (stackMap v w f).toFunctor.Faithful) :
    Represented v w f := by
  have hm : ∀ (a : AlgebraicModel v) (b : AlgebraicModel w),
      Stack.IsRepresentableByAlgebraicSpaces C Base v.base (leg v w f a b).hom.hom :=
    fun a b => h (leg v w f a b)
      (faithful_onModels (X := a.obj) (Y := b.obj) (realize v w f)
        a.data.equivBased b.data.equivBased hf)
  obtain ⟨a⟩ := v.hasModel_iff.mp hv
  obtain ⟨b⟩ := w.hasModel_iff.mp hw
  exact ⟨representable_of_onModels (X := a.obj) (Y := b.obj) (realize v w f)
    a.data.equivBased b.data.equivBased (hm a b),hm⟩

end NcCubic.Paper.RelativePGL.Stratum
