/- Reducedness and local Noetherianity of the exact-rank substacks
on every algebraic model. For the immersion criterion, the property
on all scheme base changes also passes from large to small models. -/
module
public import NcCubic.PaperRelativePGLReducedDM
public import NcCubic.PaperRelativePGLReducedDescent
public import NcCubic.StackQuotientAlgebraicModel
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalPropertyAtlas
public import StacksFrontier.AlgebraicGeometry.Stacks.ImmersionMorphism

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open FermatDimensions AlgebraicGeometry.Stack RelativeFibre Stacks.Groupoids AutStack
attribute [local instance] StackQuotient.Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : BigFppfSite.{0}} {G H : GroupoidScheme Base}
    (v : Suitable C G) (w : Suitable C H)

def ReducedModels : Prop :=
  ∀ a : AlgebraicModel v,
    Stack.HasPropertyOnSomeSchemeAtlas C Base v.base (fun Z => IsReduced Z) a.obj ∧
    Stack.HasPropertyOnSomeSchemeAtlas C Base v.base (fun Z => IsLocallyNoetherian Z) a.obj

theorem reduced_models (hs : Smooth G.source.left) (hf : FiniteBase G.objects)
    (hr : IsReduced G.objects.left) : ReducedModels v := by
  have := hf.1
  intro a
  exact ⟨property v a.obj a.data.equiv.symm hs (fun Z => IsReduced Z) hr,
    property v a.obj a.data.equiv.symm hs (fun Z => IsLocallyNoetherian Z)
      (LocallyOfFiniteType.isLocallyNoetherian G.objects.hom)⟩

variable (f : G.Hom H)

abbrev leg (a : AlgebraicModel v) (b : AlgebraicModel w) : a.obj ⟶ b.obj :=
  a.data.stackLeg b.data (stackMap v w f) a.algebraic b.algebraic

def ImmersionTests : Prop :=
  Stack.IsImmersion C Base v.base (quotientHom (realize v w f)) ∧
    ∀ (a : AlgebraicModel v) (b : AlgebraicModel w),
      Stack.IsImmersion C Base v.base (leg v w f a b).hom

theorem transfer_tests
    (h : RelativeProperty C Base v.base (Space.immersionProperty C Base v.base)
      (quotientHom (realize v w f))) : ImmersionTests v w f :=
  ⟨h,fun a b => tests_onModels (X := a.obj) (Y := b.obj) (realize v w f)
    a.data.equivBased b.data.equivBased (Space.immersionProperty C Base v.base) h⟩

variable {N : ℕ} [NeZero N] {hN : 0 < N}
    (s : Supports C hN) (u : Suitable C (pairPresentation hN))
    (i : Index N) (h3 : 3 ≤ N)

theorem projective_reduced : ReducedModels (projectiveSite s i h3) :=
  reduced_models _ (source_smooth hN (pglAction hN i h3))
    (projective_finite hN i) (geometry hN i h3).projectiveReduced

theorem framed_reduced : ReducedModels (framedSite u i h3) :=
  reduced_models _ (RelativeScheme.source_smooth hN (weightedAction hN i h3))
    (framed_finite hN i) (geometry hN i h3).framedReduced

end NcCubic.Paper.RelativePGL.Stratum
