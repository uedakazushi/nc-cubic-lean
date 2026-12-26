/- Coordinate maps of the critical schemes. -/
module

public import NcCubic.PaperCoverProduct

@[expose] public noncomputable section
namespace NcCubic.Paper.CriticalCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.AlgebraicGeometry.ProjShared (mapDomain)
open Stacks.AlgebraicGeometry.ProjTwistChain (basicOpen_le_mapDomain)
open Stacks.HomogeneousIdeal (quotientGrading quotientMk mk_mem_quotientGrading)
open Stacks.SymmetricAway (X_mem_homogeneousSubmodule_one)
open BlockRank (Potentials Poly)
attribute [local instance] MvPolynomial.gradedAlgebra

def renameQuotient {σ τ : Type} (v : τ → σ) (J : GrIdeal τ) (I : GrIdeal σ)
    (h : J.toIdeal ≤ I.toIdeal.comap (rename v).toRingHom) :
    quotientGrading J →+*ᵍ quotientGrading I where
  toRingHom := Ideal.quotientMap I.toIdeal (rename v).toRingHom h
  map_mem hx := by
    obtain ⟨p,hp,rfl⟩ := hx
    exact mk_mem_quotientGrading I (IsHomogeneous.rename_isHomogeneous hp)

variable {k m : ℕ} {f : Potentials k m} (h : SmoothPlanes f)

def blockIdeal (s : Fin k) : GrIdeal (Fin 3 ⊕ Fin m) :=
  quadricsIdeal (blockGrad (f s)) (block_quadrics (h.1 s) (h.2 s)).1

def deltaIdeal : GrIdeal (BlockIndex k m) :=
  quadricsIdeal (allGrad f) (total_quadrics h).1

def partialIdeal (L : Finset (Fin k)) : GrIdeal (BlockIndex k m) :=
  quadricsIdeal (partialGrad f L) (partial_quadrics h L).1

theorem block_cover (s : Fin k) : FiniteFlatProjection Sum.inr (blockIdeal h s) 8 :=
  finiteFlatProjection _ _ (noBase_quadrics _ _ (block_quadrics (h.1 s) (h.2 s)))
    (block_basis (h.1 s) (h.2 s)) (by simp)

theorem delta_cover : FiniteFlatProjection Sum.inr (deltaIdeal h) (8^k) :=
  finiteFlatProjection _ _ (noBase_quadrics _ _ (total_quadrics h))
    (total_basis h) (FermatThickening.bit_count k)

theorem partial_cover (L : Finset (Fin k)) : FiniteFlatProjection
    (fun j => partition L m (.inr j)) (partialIdeal h L) (8^L.card) := by
  refine finiteFlatProjection _ _ (noBase_quadrics _ _ (partial_quadrics h L))
    (partial_basis h L) ?_
  simp [Chosen]
  rw [Nat.mul_comm L.card, pow_mul]
  rfl

theorem block_le (s : Fin k) :
    (blockIdeal h s).toIdeal ≤ (deltaIdeal h).toIdeal.comap (rename (blockVariable s)).toRingHom := by
  apply Ideal.span_le.mpr
  rintro x ⟨i,rfl⟩
  exact Ideal.subset_span ⟨(s,i), allGrad_eq f s i⟩

abbrev blockMap (s : Fin k) := gradedParameters Sum.inr (blockIdeal h s)
abbrev deltaMap := gradedParameters Sum.inr (deltaIdeal h)
abbrev restrictionMap (s : Fin k) :=
  renameQuotient (blockVariable s) (blockIdeal h s) (deltaIdeal h) (block_le h s)

theorem restriction_mk (s : Fin k) (g : BlockPoly m) :
    restrictionMap h s (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (rename (blockVariable s) g) := rfl

theorem restriction_comp (s : Fin k) :
    (restrictionMap h s).comp (blockMap h s) = deltaMap h := by
  apply GradedRingHom.ext
  intro g
  change Ideal.Quotient.mk _ (rename (blockVariable s) (rename Sum.inr g)) =
      Ideal.Quotient.mk _ (rename Sum.inr g)
  rw [rename_rename]
  rfl

theorem restriction_domain (s : Fin k) :
    mapDomain _ _ (restrictionMap h s) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨j,hj⟩ := (delta_cover h).no_base x
  have he : restrictionMap h s (blockMap h s (X j)) = deltaMap h (X j) :=
    DFunLike.congr_fun (restriction_comp h s) _
  apply basicOpen_le_mapDomain _ _ (restrictionMap h s) Nat.one_pos
    (GradedRingHom.map_mem (blockMap h s) (X_mem_homogeneousSubmodule_one j))
  exact (congrArg (fun z => x ∈ Proj.basicOpen (quotientGrading (deltaIdeal h)) z) he).mpr hj

end NcCubic.Paper.CriticalCover
