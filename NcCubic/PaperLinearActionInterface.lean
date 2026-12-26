/- Linearization at the level of complex points. The matrix in this
assertion need not be given with an inverse or preserve the polynomial
before passing to projective space. -/
module
public import NcCubic.PaperLinearActionPoints
public import NcCubic.PaperFixedGroup

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory Geometry Family MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart
open CanonicalHypersurface (embedding)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
variable {n : ℕ} (F : Equation (n+1) ℂ)

abbrev structureMap : F.hypersurface ⟶ Spec (CommRingCat.of ℂ) :=
  embedding F.form F.homogeneous ≫ projToSpecCoeff ℂ n

abbrev over : Over (Spec (CommRingCat.of ℂ)) := Over.mk (structureMap F)

def Represents (φ : Aut (over F)) (g : Mat (n+1)) : Prop :=
  ∀ (x : Fin (n+1) → ℂ) (hx : x ≠ 0) (h : eval x F.form = 0),
    ∃ hy : g.mulVec x ≠ 0,
      embedding F.form F.homogeneous (φ.asIso.hom.left (point F x hx h)) = ambientPoint (g.mulVec x) hy

def Linear : Prop := ∀ φ : Aut (over F), ∃ g : Mat (n+1), Represents F φ g

theorem Represents.form {φ : Aut (over F)} {g : Mat (n+1)} (hr : Represents F φ g)
    (x : Fin (n+1) → ℂ) (h : eval x F.form = 0) : eval (g.mulVec x) F.form = 0 := by
  by_cases hx : x = 0
  · rwa [hx,Matrix.mulVec_zero,← hx]
  obtain ⟨hy,he⟩ := hr x hx h
  rw [← mem_ambientPoint _ hy F.homogeneous,← he]
  change Ideal.Quotient.mk F.coneIdeal.toIdeal F.form ∈
    (φ.asIso.hom.left (point F x hx h)).asHomogeneousIdeal
  have hz : Ideal.Quotient.mk F.coneIdeal.toIdeal F.form = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [hz]
  exact (φ.asIso.hom.left (point F x hx h)).asHomogeneousIdeal.toIdeal.zero_mem

theorem Represents.apply {φ : Aut (over F)} {g : Mat (n+1)} (hr : Represents F φ g)
    (x : Fin (n+1) → ℂ) (hx : x ≠ 0) (h : eval x F.form = 0) :
    ∃ hy : g.mulVec x ≠ 0, φ.asIso.hom.left (point F x hx h) =
      point F (g.mulVec x) hy (hr.form F x h) := by
  obtain ⟨hy,he⟩ := hr x hx h
  refine ⟨hy,(embedding F.form F.homogeneous).isClosedEmbedding.injective ?_⟩
  rw [embedding_point,he]

end NcCubic.Paper.LinearAction
