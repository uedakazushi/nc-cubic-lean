/- One slice on the ambient projective quotient suffices for all
the exact-rank quotients, in both presentations. -/
module
public import NcCubic.PaperRelativePGLReducedSlice
public import NcCubic.PaperRelativePGLReducedModelPoints
public import NcCubic.StackQuotientModelDM
public import NcCubic.StackQuotientFiniteDimension

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Stratum
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Relative StackQuotient
open FermatDimensions AlgebraicGeometry.Stack RelativeFibre Stacks.Groupoids
attribute [local instance] StackQuotient.Suitable.pointTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {hN : 0 < N}
  (s : Supports C hN) (u : Suitable C (pairPresentation hN))
  (i : Index N) (h3 : 3 ≤ N)

theorem restricted_slice (v : Slice.Cover s.pair) :
    Nonempty (Slice.Cover (projectiveSite s i h3)) :=
  exists_slice _ s.pair _ (projective_source hN i h3) v

theorem restricted_dimension (v : Slice.Cover s.pair) :
    ∃ d : ℕ, topologicalKrullDim (projectiveSite s i h3).points = (d : WithBot ℕ∞) ∧
      topologicalKrullDim (framedSite u i h3).points = (d : WithBot ℕ∞) ∧
      (d : ℤ) = relativeDim N (count i) := by
  obtain ⟨w⟩ := restricted_slice s i h3 v
  let X := (projective hN i).left
  let Y := (projectiveSite s i h3).points
  have hd : topologicalKrullDim ((projectiveSite s i h3).atlas ⁻¹' (Set.univ : Set Y)) =
      (projectiveDimension N (count i) : WithBot ℕ∞) := by
    rw [Set.preimage_univ]
    exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq.trans
      (projective_dimension hN i h3)
  obtain ⟨d,he,hf⟩ := Dim.dimension_of_preimage (projectiveSite s i h3) w (N^2-1)
    (source_dimension hN (pglAction hN i h3))
    ⟨projective_finite hN i,arrows_finite (pglAction hN i h3) (projective_finite hN i)⟩
    isClosed_univ hd
  have h := (Homeomorph.Set.univ Y).isHomeomorph.topologicalKrullDim_eq.symm.trans he
  exact ⟨d,h,(comparisonHomeo s u i h3).isHomeomorph.topologicalKrullDim_eq.trans h,
    hf.trans (dimension_formula h3 i)⟩

theorem projective_dm (v : Slice.Cover s.pair) (a : (projectiveSite s i h3).HasModel) :
    (projectiveSite s i h3).FiniteTypeDM := by
  obtain ⟨w⟩ := restricted_slice s i h3 v
  exact (projectiveSite s i h3).finiteTypeDM_of_cover a
    ((projectiveSite s i h3).finite_models (source_smooth hN (pglAction hN i h3))
      (projective_finite hN i)) w

theorem framed_dm (a : (projectiveSite s i h3).FiniteTypeDM) :
    (framedSite u i h3).FiniteTypeDM := by
  obtain ⟨h⟩ := stack_equivalence s u i h3
  let e := StacksRepresentableCFG.EquivalenceOver.ofFunctorIsEquivalenceOver
    (comparisonMap s u i h3).w h
  obtain ⟨X,⟨k⟩⟩ := a.2.1
  exact ⟨isDeligneMumfordStackUniv_of_equivalenceOver C Base u.base
    (𝒳 := (projectiveSite s i h3).quotient) (𝒴 := (framedSite u i h3).quotient) e.symm a.1,
    ⟨X,⟨e.trans k⟩⟩,(framedSite u i h3).finite_models
      (RelativeScheme.source_smooth hN (weightedAction hN i h3)) (framed_finite hN i)⟩

end NcCubic.Paper.RelativePGL.Stratum
