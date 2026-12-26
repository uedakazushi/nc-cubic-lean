/- Transfer finiteness of derived sections to global derivations and
combine the geometric and infinitesimal arguments. -/
module
public import NcCubic.PaperHomogeneousSections
public import NcCubic.PaperHomogeneousRationalFields
public import NcCubic.PaperHomogeneousReduction
public import NcCubic.Geometry.ProjectiveSectionBracket
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison
public import StacksFrontier.AlgebraicGeometry.Cohomology.DerivedSections

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous
open AlgebraicGeometry CategoryTheory Geometry VectorFields
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra fieldScalars HasDerivedCategory.standard
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- Projectivity over the complex numbers, expressed by a closed immersion
into some projective space over the base. -/
def Projective (f : X ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ ProjectiveAmbient n), IsClosedImmersion i ∧ i ≫ projToSpecCoeff ℂ n = f

/-- A transitive finite-type algebraic family of automorphisms. A transitive
action of an algebraic group supplies such a family by forgetting multiplication.
Only transitivity on complex points is required. -/
def IsHomogeneous (f : X ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∃ (Y : Scheme) (g : Y ⟶ Spec (CommRingCat.of ℂ)) (_ : LocallyOfFiniteType g)
    (_ : QuasiCompact g) (F : Family g f) (x : Point f ℂ), F.RationalTransitive x

/-- For a geometrically transitive family, the parameter scheme is
allowed to be only locally of finite type. -/
def GeometricallyTransitive (f : X ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∃ (Y : Scheme) (g : Y ⟶ Spec (CommRingCat.of ℂ)) (_ : LocallyOfFiniteType g)
    (F : Family g f) (x : Point f ℂ), F.Transitive x

theorem embedding_dimension {n : ℕ} (i : X ⟶ ProjectiveAmbient n)
    [IsClosedImmersion i] (hdim : 2 ≤ topologicalKrullDim X) : 2 ≤ n := by
  have h := hdim.trans i.isClosedEmbedding.isInducing.topologicalKrullDim_le
  rw [Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin ℂ (r := n+1) (by omega),
    Nat.add_sub_cancel] at h
  exact_mod_cast h

theorem finite_zero (p : Y ⟶ Spec (CommRingCat.of ℂ)) (F : Y.Modules)
    (h : Module.Finite ℂ ((ModuleCat.restrictScalars
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom).obj
        (((moduleGlobalSections Y).rightDerived 0).obj F))) :
    Module.Finite ℂ (global p F) :=
  Module.Finite.equiv (((ModuleCat.restrictScalars
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop).hom).mapIso
      ((moduleGlobalSections Y).rightDerivedZeroIsoSelf.app F)).toLinearEquiv)

theorem transfer [Smooth f] [ConnectedSpace X]
    (p : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (i : X ⟶ Y) [IsClosedImmersion i] (hi : i ≫ p = f)
    (h : ∀ F : Y.Modules, F.IsCoherent → Module.Finite ℂ (global p F)) :
    IsIntegral X ∧ FiniteDimensional ℂ (Fields f) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsProper f := by rw [← hi]; infer_instance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact ⟨integral f,finite_of_closed f p i hi h⟩

theorem produce [LocallyOfFiniteType f] [IsIntegral X] [FiniteDimensional ℂ (Fields f)]
    (ht : IsHomogeneous f) (hdim : 2 ≤ topologicalKrullDim X) : HasPoisson f := by
  obtain ⟨G,g,hg,hq,F,x,hF⟩ := ht
  obtain ⟨D,E,he⟩ := F.fields_of_rational x hF hdim
  exact poisson_of_independent he

theorem produce_geometric [LocallyOfFiniteType f] [IsIntegral X] [FiniteDimensional ℂ (Fields f)]
    (ht : GeometricallyTransitive f) (hdim : 2 ≤ topologicalKrullDim X) : HasPoisson f := by
  obtain ⟨G,g,hg,F,x,hF⟩ := ht
  obtain ⟨D,E,he⟩ := F.fields x hF hdim
  exact poisson_of_independent he

end NcCubic.Paper.Homogeneous
