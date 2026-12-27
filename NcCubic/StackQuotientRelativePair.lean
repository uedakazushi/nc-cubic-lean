/- The absolute pair maps of the two smooth finite type
presentations are unramified, as required for étale slicing. -/
module
public import NcCubic.StackQuotientPair
public import NcCubic.PaperRelativeSchemeFinite
public import NcCubic.PaperRelativeSchemeUnramified

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry StackQuotient
variable {N : ℕ} [NeZero N] (hN : 0 < N)

theorem absolute_cubic : Unramified (absolutePair (cubicPresentation hN)) :=
  absolute_unramified _ (source_smooth hN (action hN)) (cubic_unramified hN)

theorem absolute_pair : Unramified (absolutePair (pairPresentation hN)) :=
  absolute_unramified _ (source_smooth hN (pairAction hN)) (pair_unramified hN)

theorem finite_cubic : FiniteBase (cubicPresentation hN).objects ∧
    FiniteBase (cubicPresentation hN).arrows :=
  ⟨base_finite hN, arrows_finite (action hN) (base_finite hN)⟩

theorem finite_pair : FiniteBase (pairPresentation hN).objects ∧
    FiniteBase (pairPresentation hN).arrows :=
  ⟨total_finite hN, arrows_finite (pairAction hN) (total_finite hN)⟩

end NcCubic.Paper.RelativeScheme
