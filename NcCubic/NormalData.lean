/- One choice of coordinates for all conclusions in the normal form theorem. -/
module
public import NcCubic.NormalCoordinates
public import NcCubic.ExteriorComparison
public import NcCubic.BlockNonzero

@[expose] public noncomputable section
namespace NcCubic.Paper
open BlockRank MvPolynomial JacobianBlocks

/-- The inputs in the converse: a basis and a block decomposition of F.
No Poisson tensor or bivector is part of this datum. -/
structure BlockData {N : ℕ} (F : CubicPolynomial N) where
  k : ℕ
  m : ℕ
  positive : 1 ≤ k
  size_eq : N = 3*k+m
  basis : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N)
  f : Potentials k m
  degree : ∀ s, (f s).IsHomogeneous 3
  sum_eq : polynomialInBasis F basis = ∑ s, part f s

namespace BlockData
variable {N : ℕ} {F : CubicPolynomial N} (D : BlockData F)

def volume : ⋀[ℂ]^3 (CoordinateSpace N) :=
  ∑ s : Fin D.k, exteriorPower.ιMulti ℂ 3 (fun j => D.basis (.inl (s,j)))

def tensor : Trivector N := exteriorTrivectorEquiv N D.volume

theorem block : HasBlockTrivector D.tensor D.basis :=
  (hasBlockTrivector_iff_exterior _ _).mpr ((exteriorTrivectorEquiv N).symm_apply_apply _)

theorem form : HasBlockNormalForm F D.tensor :=
  ⟨D.k,D.m,D.positive,D.size_eq,D.basis,D.f,D.degree,D.block,D.sum_eq⟩

theorem of_form {P : Trivector N} (hp : HasBlockNormalForm F P) :
    ∃ D : BlockData F, P = D.tensor := by
  obtain ⟨k,m,hk,he,b,f,hf,hp,hs⟩ := hp
  refine ⟨⟨k,m,hk,he,b,f,hf,hs⟩, ?_⟩
  exact (LinearEquiv.symm_apply_eq _).mp ((hasBlockTrivector_iff_exterior P b).mp hp)

def Formulas : Prop :=
  HasBlockTrivector D.tensor D.basis ∧ D.tensor ≠ 0 ∧
  (∀ g h, polynomialInBasis (bracketFromCoefficients (contractionCoefficients F D.tensor) g h)
      D.basis = blockBracket D.f (polynomialInBasis g D.basis) (polynomialInBasis h D.basis)) ∧
  CoordinateIdentities D.f ∧
  SatisfiesJacobi (bracketFromCoefficients (contractionCoefficients F D.tensor))

theorem formulas : D.Formulas :=
  ⟨D.block, normalForm_trivector_ne_zero D.form,
   normalForm_bracket_covariance F D.tensor D.basis D.f D.block D.sum_eq,
   coordinateIdentities D.f, normalForm_satisfiesJacobi F D.tensor D.form⟩

end BlockData
end NcCubic.Paper
