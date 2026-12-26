/- Linear projection of the projective schemes defined by critical ideals. -/
module

public import NcCubic.PaperCoverProj
public import NcCubic.PaperCoverBlocks
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
public import StacksFrontier.AlgebraicGeometry.SegreEmbedding.ProjPoly
public import StacksFrontier.AlgebraicGeometry.ProjIdealSheaf.HomogeneousIdealSheaf

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
open Stacks.AlgebraicGeometry.ProjShared (mapDomain)
open Stacks.AlgebraicGeometry.ProjTwistChain (basicOpen_le_mapDomain)
open Stacks.AlgebraicGeometry.ProjPoly (renameGradedHom)
open Stacks.HomogeneousIdeal (quotientGrading quotientMk)
open Stacks.SymmetricAway (X_mem_homogeneousSubmodule_one chartRing)
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev GrIdeal (σ : Type) := HomogeneousIdeal (homogeneousSubmodule σ ℂ)
abbrev space (σ : Type) : Scheme := Proj (homogeneousSubmodule σ ℂ)

variable {σ τ α : Type} (u : τ → σ) (I : GrIdeal σ)

abbrev locus : Scheme := Proj (quotientGrading I)

def embedding : locus I ⟶ space σ :=
  Proj.map (quotientMk I) (Proj.irrelevant_le_map_of_surjective _
    (Stacks.HomogeneousIdeal.surjective_quotientMk _))

instance : IsClosedImmersion (embedding I) := Proj.isClosedImmersion_map_quotientMk _

theorem mem_locus (x : space σ) :
    x ∈ Set.range (embedding I) ↔ I.toIdeal ≤ x.asHomogeneousIdeal.toIdeal :=
  ProjectiveSpectrum.Proj.mem_range_map_quotientMk_iff _ I x

def gradedParameters : homogeneousSubmodule τ ℂ →+*ᵍ quotientGrading I :=
  (quotientMk I).comp (renameGradedHom ℂ u)

theorem gradedParameters_X (j : τ) :
    gradedParameters u I (X j) = Ideal.Quotient.mk I.toIdeal (X (u j)) := by
  change Ideal.Quotient.mk I.toIdeal (rename u (X j)) = _
  rw [rename_X]

abbrev parameterOpen (j : τ) :=
  Proj.basicOpen (quotientGrading I) (gradedParameters u I (X j))

def NoBasePoints : Prop := ∀ x : locus I, ∃ j, x ∈ parameterOpen u I j

theorem NoBasePoints.domain {u : τ → σ} {I : GrIdeal σ} (h : NoBasePoints u I) :
    mapDomain _ _ (gradedParameters u I) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨j,hj⟩ := h x
  exact basicOpen_le_mapDomain _ _ (gradedParameters u I) Nat.one_pos
    (X_mem_homogeneousSubmodule_one j) hj

def projection (h : NoBasePoints u I) : locus I ⟶ space τ :=
  projMap (gradedParameters u I) h.domain

theorem projection_preimage (h : NoBasePoints u I) (j : τ) :
    (projection u I h) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule τ ℂ) (X j) =
      parameterOpen u I j :=
  projMap_preimage _ h.domain (X_mem_homogeneousSubmodule_one j)

/-- The degree is specified by actual bases of the degree-zero localized rings.
By `projMap_restrict` these are the ring maps of the restricted morphisms. -/
structure FiniteFlatProjection (d : ℕ) : Prop where
  no_base : NoBasePoints u I
  finite : IsFinite (projection u I no_base)
  flat : Flat (projection u I no_base)
  surjective : Surjective (projection u I no_base)
  rank : ∀ j, FreeOn (Away.map (gradedParameters u I) (X j)) (Fin d)

theorem finiteFlatProjection (h : NoBasePoints u I) {E : Type} [Fintype E] [Nonempty E]
    (hb : HasParameterBasis u I.toIdeal E) {d : ℕ} (hd : Fintype.card E = d) :
    FiniteFlatProjection u I d := by
  have hf : FreeOn (gradedParameters u I : MvPolynomial τ ℂ →+* (MvPolynomial σ ℂ ⧸ I.toIdeal)) E := hb.freeOn
  obtain ⟨hfin,hflat,hs⟩ := projMap_FFS _ h.domain hf X X_mem_homogeneousSubmodule_one
    (Stacks.ProjectiveSpace.iSup_basicOpen_X_eq_top ℂ τ)
  exact ⟨h,hfin,hflat,hs,fun j => (free_away _ hf (X_mem_homogeneousSubmodule_one j)).reindex
    (Fintype.equivFinOfCardEq hd)⟩

def quadricsIdeal (g : α → MvPolynomial σ ℂ) (hg : ∀ i, (g i).IsHomogeneous 2) : GrIdeal σ where
  toSubmodule := Ideal.span (Set.range g)
  is_homogeneous' := quadratic_homogeneous g hg

variable [Fintype σ] [Fintype τ] [Fintype α] (e : α ⊕ τ ≃ σ)
    (g : α → MvPolynomial σ ℂ) (h : IsQuadraticFamily e g)

theorem noBase_quadrics :
    NoBasePoints (fun j => e (.inr j)) (quadricsIdeal g h.1) := by
  intro x
  by_contra! hn
  let p := embedding (quadricsIdeal g h.1) x
  have hp : Ideal.span (Set.range g) ≤ p.asHomogeneousIdeal.toIdeal :=
    (mem_locus _ _).mp ⟨x,rfl⟩
  have ht : Ideal.span (Set.range (parameters e)) ≤ p.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le, Set.range_subset_iff]
    intro j
    by_contra hj
    apply hn j
    rw [parameterOpen, gradedParameters_X]
    exact (Proj.mem_basicOpen _ _ _).mpr hj
  have hv : vanishingIdeal ℂ ({0} : Set (σ → ℂ)) ≤ p.asHomogeneousIdeal.toIdeal := by
    rw [← (parameters_of_quadrics e g h).radical, Ideal.ofList_append, ideal_enumerate,
      ideal_enumerate]
    exact (Ideal.radical_mono (sup_le hp ht)).trans p.isPrime.radical.le
  obtain ⟨i,hi⟩ := Stacks.ProjectiveSpace.exists_mem_basicOpen_X p
  apply (Proj.mem_basicOpen _ _ _).mp hi
  apply hv
  rw [mem_vanishingIdeal_singleton_iff]
  simp

theorem quadrics_projection :
    FiniteFlatProjection (fun j => e (.inr j)) (quadricsIdeal g h.1) (2 ^ Fintype.card α) := by
  classical
  exact finiteFlatProjection _ _ (noBase_quadrics e g h) (free_quadrics e g h)
    (by simp)

end NcCubic.Paper.CriticalCover
