/- Changing the models of a cospan preserves the specified legs
of the pullback cone, including their comparison isomorphisms. -/
module
public import NcCubic.PolarRelativeCorners
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverBased

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor TwoFibreProductOver
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

universe v w t
variable {C : Type 1} [Category.{0} C]

def leftIso {A : BasedCategory.{v,1} C} {B : BasedCategory.{w,1} C}
    {D : BasedCategory.{t,1} C} (f : A ⥤ᵇ B) {g h : B ⥤ᵇ D} (α : g ≅ h) :
    f.comp g ≅ f.comp h :=
  BasedNatIso.mkNatIso
    (isoWhiskerLeft f.toFunctor ((BasedNatTrans.forgetful _ _).mapIso α))
    (BasedCategory.whiskerLeft f α.hom).isHomLift'

def rightIso {A : BasedCategory.{v,1} C} {B : BasedCategory.{w,1} C}
    {D : BasedCategory.{t,1} C} {f g : A ⥤ᵇ B} (α : f ≅ g) (h : B ⥤ᵇ D) :
    f.comp h ≅ g.comp h :=
  BasedNatIso.mkNatIso
    (isoWhiskerRight ((BasedNatTrans.forgetful _ _).mapIso α) h.toFunctor)
    (BasedCategory.whiskerRight α.hom h).isHomLift'

theorem based_eq {A : BasedCategory.{v,1} C} {B : BasedCategory.{w,1} C}
    {f g : A ⥤ᵇ B} (h : f.toFunctor = g.toFunctor) : f = g := by
  cases f
  cases g
  cases h
  rfl

namespace Model
variable {X Y Z W : BasedCategory.{1,1} C}
  (a : Model X) (b : Model Y) (c : Model Z) (d : Model W)

abbrev equivBased : BasedCategory.Equivalence a.small X :=
  a.equiv.toBasedEquivalence

def legIso {u v : W ⥤ᵇ X} (α : u ≅ v) : d.leg a u ≅ d.leg a v :=
  rightIso (leftIso d.equivBased.functor α) a.equivBased.inverse

def legComp (u : W ⥤ᵇ X) (f : X ⥤ᵇ Z) :
    (d.leg a u).comp (a.leg c f) ≅ d.leg c (u.comp f) :=
  leftIso (d.equivBased.functor.comp u)
    (rightIso a.equivBased.counitIso (f.comp c.equivBased.inverse))

def legOfComm (f : X ⥤ᵇ Z) (g : a.small ⥤ᵇ c.small)
    (h : a.equiv.hom.functor ⋙ f.toFunctor = g.toFunctor ⋙ c.equiv.hom.functor) :
    a.leg c f ≅ g := by
  have he : a.leg c f = g.comp (c.equivBased.functor.comp c.equivBased.inverse) :=
    based_eq (congrArg (fun k => k ⋙ c.equiv.inv.functor) h)
  exact eqToIso he ≪≫ leftIso g c.equivBased.unitIso

theorem legEquiv (u : W ⥤ᵇ X) (hu : u.toFunctor.IsEquivalence) :
    (d.leg a u).toFunctor.IsEquivalence := by
  have : d.equivBased.functor.toFunctor.IsEquivalence :=
    d.equivBased.equiv.isEquivalence_functor
  have : a.equivBased.inverse.toFunctor.IsEquivalence :=
    a.equivBased.equiv.isEquivalence_inverse
  change (d.equivBased.functor.toFunctor ⋙ u.toFunctor ⋙
    a.equivBased.inverse.toFunctor).IsEquivalence
  infer_instance

def legCone (u : W ⥤ᵇ X) (f : X ⥤ᵇ Z) (j : W ⥤ᵇ Z) (v : a.small ⥤ᵇ c.small)
    (e : u.comp f ≅ j) (h : a.leg c f ≅ v) :
    d.leg c j ≅ (d.leg a u).comp v :=
  (legIso c d e).symm ≪≫ (legComp a c d u f).symm ≪≫ leftIso (d.leg a u) h

variable (f : X ⥤ᵇ Z) (g : Y ⥤ᵇ Z)

def prodModel : Model (product f g) where
  small := a.smallProduct b c f g
  equiv := a.productEquiv b c f g
  src := TwoFibreProductOver.isFiberedInGroupoids _ _ _ _ _ a.src b.src c.src
    (a.leg c f).w (b.leg c g).w
  tgt := fibred_product f g a.tgt c.tgt b.tgt

def fstSmall : (a.prodModel b c f g).small ⥤ᵇ a.small := ⟨fst _ _ _ _ _,fst_comp_eq⟩
def sndSmall : (a.prodModel b c f g).small ⥤ᵇ b.small := ⟨snd _ _ _ _ _,snd_comp_eq⟩

def fstIso : (a.prodModel b c f g).leg a (first f g) ≅ a.fstSmall b c f g :=
  legOfComm _ _ _ _ rfl

def sndIso : (a.prodModel b c f g).leg b (second f g) ≅ a.sndSmall b c f g :=
  legOfComm _ _ _ _ rfl

end Model
end NcCubic.Paper.RelativeFibre.Descent
