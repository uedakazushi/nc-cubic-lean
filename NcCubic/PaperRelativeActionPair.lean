/- The full functor of points of the affine Jacobi scheme. -/
module
public import NcCubic.PaperRelativeActionCoordinates

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeAction
open MvPolynomial JacobiEquations Family Relative
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

def ambientPoints (N : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] :
    Cubic N A × Exterior N A ≃ (Ambient N →ₐ[ℂ] A) :=
  Equiv.ofBijective (fun x => evaluate x.1.val x.2) (by
    constructor
    · intro x y he
      change evaluate x.1.val x.2 = evaluate y.1.val y.2 at he
      refine Prod.ext ((cubicPoints N A).symm.injective ?_) ((basis N A).equivFun.injective ?_)
      · exact AlgHom.ext fun p => by
          rw [← evaluate_C_apply _ x.2 p,← evaluate_C_apply _ y.2 p,he]
      · funext s
        rw [← evaluate_X x.1.val,← evaluate_X y.1.val,he]
    · intro f
      obtain ⟨F,P,hF,h⟩ := evaluate_surjective f
      exact ⟨(⟨F,hF⟩,P),h⟩)

def ringPoints (N : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] :
    (PairRing N →ₐ[ℂ] A) ≃
      {f : Ambient N →ₐ[ℂ] A // Relative.equations N ≤ RingHom.ker f.toRingHom} where
  toFun f := ⟨f.comp (Ideal.Quotient.mkₐ ℂ _),by
    intro p hp
    change f (Ideal.Quotient.mk _ p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]⟩
  invFun f := Ideal.Quotient.liftₐ _ f.val (fun _ hp => f.property hp)
  left_inv _ := Ideal.Quotient.algHom_ext ℂ (Ideal.Quotient.liftₐ_comp _ _ _)
  right_inv _ := Subtype.ext (Ideal.Quotient.liftₐ_comp _ _ _)

def pairPoints (N : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] :
    (PairRing N →ₐ[ℂ] A) ≃ Couple N A :=
  (ringPoints N A).trans ((ambientPoints N A).symm.subtypeEquiv fun f => by
    obtain ⟨x,rfl⟩ := (ambientPoints N A).surjective f
    rw [Equiv.symm_apply_apply]
    exact pair_equations x.1 x.2)

theorem pairPoints_spec (f : PairRing N →ₐ[ℂ] A) :
    evaluate (pairPoints N A f).val.1.val (pairPoints N A f).val.2 =
      f.comp (Ideal.Quotient.mkₐ ℂ (Relative.equations N)) :=
  (ambientPoints N A).apply_symm_apply _

theorem pairPoints_base (f : PairRing N →ₐ[ℂ] A) (g : A →ₐ[ℂ] B) :
    pairPoints N B (g.comp f) = (pairPoints N A f).base g := by
  apply Subtype.ext
  apply (ambientPoints N B).injective
  exact (pairPoints_spec _).trans ((congrArg (g.comp ·) (pairPoints_spec f)).symm.trans
    (evaluate_base _ _ _))

end NcCubic.Paper.RelativeAction
