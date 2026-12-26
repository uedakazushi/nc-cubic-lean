/- Two representatives differing by a scalar act alike on points.
Conversely a representative of the identity is scalar, even if matrix
invertibility was not part of its construction. -/
module
public import NcCubic.PaperLinearActionScheme
public import NcCubic.PaperLinearActionExt

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory Geometry Family MvPolynomial
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {N n : ℕ}

theorem ambientPoint_eq_of_mk_eq {M K : GLN N ℂ}
    (he : Matrix.ProjGenLinGroup.mk M = Matrix.ProjGenLinGroup.mk K)
    (x : Fin N → ℂ) (hm : M.val.mulVec x ≠ 0) (hk : K.val.mulVec x ≠ 0) :
    ambientPoint (M.val.mulVec x) hm = ambientPoint (K.val.mulVec x) hk := by
  obtain ⟨u,rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d p hp
  have hd := (mem_homogeneousSubmodule d _).mp hp
  rw [mem_ambientPoint _ _ hd,mem_ambientPoint _ _ hd,
    ← substitution_eval,← substitution_eval,substitution M,substitution,
    mul_inv_rev,transform_mul,AlgHom.comp_apply,← map_inv,
    transform_scalar _ (transform_homogeneous hd M⁻¹),map_mul,eval_C]
  simp

variable (F : Equation (n+1) ℂ) {φ ψ : Aut (over F)} {M K : GLN (n+1) ℂ}

theorem Represents.of_mk_eq (h : Represents F φ M.val)
    (he : Matrix.ProjGenLinGroup.mk M = Matrix.ProjGenLinGroup.mk K) :
    Represents F φ K.val := by
  intro x hx ha
  obtain ⟨hy,hy'⟩ := h x hx ha
  have hz := result_ne K hx
  exact ⟨hz,hy'.trans (ambientPoint_eq_of_mk_eq he x hy hz)⟩

theorem Represents.unique (hN : 2 ≤ n+1) {A : Mat (n+1)}
    (h : Represents F φ A) (h' : Represents F ψ A) : φ = ψ := by
  apply aut_ext F hN
  intro x hx he
  obtain ⟨hy,hy'⟩ := h x hx he
  obtain ⟨_,hz'⟩ := h' x hx he
  exact (embedding F.form F.homogeneous).isClosedEmbedding.injective (hy'.trans hz'.symm)

theorem Represents.identity : Represents F 1 1 := by
  intro x hx he
  rw [Matrix.one_mulVec]
  exact ⟨hx,embedding_point F x hx he⟩

theorem Represents.mk_one (hN : 3 ≤ n+1) (h : Represents F 1 M.val) :
    Matrix.ProjGenLinGroup.mk M = 1 := by
  obtain ⟨u,hu⟩ := h.scalar F hN
  rw [show M = Family.scalar (n+1) u from Units.ext hu]
  exact Matrix.ProjGenLinGroup.mk_scalar u

end NcCubic.Paper.LinearAction
