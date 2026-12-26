/- Affine models before restriction to the smooth open. -/
module
public import NcCubic.PaperRelativeActionPair
public import NcCubic.PaperRelativeActionBase
public import NcCubic.PaperRelativeSchemeRepresentedAction
public import NcCubic.PaperRelativeSchemeAffine
public import NcCubic.PaperFamilyAffine

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeGroup RelativeAction Family JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ}

abbrev CoeffSpace (N : ℕ) : Over Base := affine (CoefficientRing N)
abbrev PairSpace (N : ℕ) : Over Base := affine (PairRing N)

def includeCoefficients (N : ℕ) : CoefficientRing N →ₐ[ℂ] PairRing N :=
  (Ideal.Quotient.mkₐ ℂ (Relative.equations N)).comp
    (IsScalarTower.toAlgHom ℂ (CoefficientRing N) (Relative.Ambient N))

def forgetPair (N : ℕ) : PairSpace N ⟶ CoeffSpace N := affineMap (includeCoefficients N)

theorem forget_eq (N : ℕ) : (forgetPair N).left = projection (genericForm N) := rfl

theorem forget_affine (N : ℕ) : IsAffineHom (forgetPair N).left := by
  rw [forget_eq]; infer_instance

theorem forget_finite (N : ℕ) : LocallyOfFinitePresentation (forgetPair N).left := by
  rw [forget_eq]; infer_instance

theorem include_spec {A : Type} [CommRing A] [Algebra ℂ A]
    (f : PairRing N →ₐ[ℂ] A) :
    cubicPoints N A (f.comp (includeCoefficients N)) = (pairPoints N A f).val.1 := by
  apply (cubicPoints N A).symm.injective
  rw [Equiv.symm_apply_apply]
  apply AlgHom.ext
  intro p
  rw [← evaluate_C_apply _ (pairPoints N A f).val.2,pairPoints_spec]
  rfl

variable (N : ℕ) [NeZero N]

def cubics : Equivariant N (CoeffSpace N) where
  V X := Cubic N (Global X)
  action X := inferInstanceAs (MulAction (Point N (Global X)) (Cubic N (Global X)))
  equiv X := (hom (CoefficientRing N) X).trans (cubicPoints N (Global X))
  map f := Cubic.base (pull f)
  map_comp f x := by simp only [Equiv.trans_apply,hom_comp,cubicPoints_base]
  map_smul f g x := Cubic.base_smul (pull f) g x

def pairs : Equivariant N (PairSpace N) where
  V X := Couple N (Global X)
  action X := inferInstanceAs (MulAction (Point N (Global X)) (Couple N (Global X)))
  equiv X := (hom (PairRing N) X).trans (pairPoints N (Global X))
  map f := Couple.base (pull f)
  map_comp f x := by simp only [Equiv.trans_apply,hom_comp,pairPoints_base]
  map_smul f g x := Couple.base_smul (pull f) g x

abbrev fullAction : PointAction (object N) (CoeffSpace N) := (cubics N).induced
abbrev fullPairAction : PointAction (object N) (PairSpace N) := (pairs N).induced

def valueCubic (X : Over Base) : (X ⟶ CoeffSpace N) ≃ Cubic N (Global X) :=
  (cubics N).equiv X

def valuePair (X : Over Base) : (X ⟶ PairSpace N) ≃ Couple N (Global X) :=
  (pairs N).equiv X

theorem value_cubic_act {X : Over Base} (g : X ⟶ object N) (x : X ⟶ CoeffSpace N) :
    valueCubic N X ((fullAction N).act g x) = value N X g • valueCubic N X x :=
  (cubics N).induced_apply g x

theorem value_pair_act {X : Over Base} (g : X ⟶ object N) (x : X ⟶ PairSpace N) :
    valuePair N X ((fullPairAction N).act g x) = value N X g • valuePair N X x :=
  (pairs N).induced_apply g x

theorem value_forget {X : Over Base} (x : X ⟶ PairSpace N) :
    valueCubic N X (x ≫ forgetPair N) = (valuePair N X x).val.1 := by
  change cubicPoints N _ (hom _ _ (x ≫ affineMap (includeCoefficients N))) =
    (pairPoints N _ (hom _ _ x)).val.1
  rw [hom_post,include_spec]

theorem forget_act {X : Over Base} (g : X ⟶ object N) (x : X ⟶ PairSpace N) :
    (fullPairAction N).act g x ≫ forgetPair N = (fullAction N).act g (x ≫ forgetPair N) := by
  apply (valueCubic N X).injective
  rw [value_forget,value_pair_act,value_cubic_act,value_forget,Couple.smul_fst]

end NcCubic.Paper.RelativeScheme
