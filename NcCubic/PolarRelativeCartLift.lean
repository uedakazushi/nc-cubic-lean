/- The functor between pointwise groupoid fibrations sends the
canonical cartesian lift to the canonical one, accounting for the
equality between restriction and the map of object spaces. -/
module
public import NcCubic.PolarRelativeIsoPresentation

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false


variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


open CategoryTheory.Functor Pseudofunctor
variable (φ : GroupoidInAlgebraicSpaces.Hom X Y) (T : BigFppfOver C S hS)
    (x : X.objects.obj.obj (op T)) (V : Over T)

abbrev pointPseudo (X : GroupoidInAlgebraicSpaces C S hS B) :=
  (evaluationGroupoidFunctor X.toGroupoidInFunctors ⋙ Grpd.forgetToCat).toPseudofunctor'

abbrev cart (X : GroupoidInAlgebraicSpaces C S hS B) (x : X.objects.obj.obj (op T)) :=
  CoGrothendieck.cartesianLift (F := pointPseudo X) x V.hom

theorem naturalObject :
    (evaluation φ V.left).obj (X.objects.obj.map V.hom.op x) =
      Y.objects.obj.map V.hom.op ((evaluation φ T).obj x) :=
  φ.toGroupoidHom.mapObjects.naturality_apply V.hom.op x

theorem cart_fiber :
    (quotientPointwiseMap φ).map (cart T V X x) =
      (⟨V.hom,eqToHom (naturalObject φ T x V)⟩ :
        (⟨V.left,(evaluation φ V.left).obj (X.objects.obj.map V.hom.op x)⟩ :
          CoGrothendieck (pointPseudo Y)) ⟶ ⟨T,(evaluation φ T).obj x⟩) := by
  refine CoGrothendieck.hom_ext_heq _ _ rfl (heq_of_eq ?_)
  simp only [quotientPointwiseMap, CoGrothendieck.map_map_fiber]
  obtain ⟨h,hh⟩ := (quotientPointwiseMapData φ).2.2 V.hom.op.toLoc
  rw [hh]
  simp only [eqToIso.hom,Cat.eqToHom_app]
  change (evaluation φ V.left).map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id,Category.id_comp]

private theorem cart_transport (Y : GroupoidInAlgebraicSpaces C S hS B)
    (y : Y.objects.obj.obj (op T)) (v : Y.objects.obj.obj (op V.left))
    (e : v = Y.objects.obj.map V.hom.op y) :
    (CoGrothendieck.ι (pointPseudo Y) V.left).map (eqToHom e.symm) ≫
      (⟨V.hom,eqToHom e⟩ :
        (⟨V.left,v⟩ : CoGrothendieck (pointPseudo Y)) ⟶ ⟨T,y⟩) = cart T V Y y := by
  subst v
  simp only [eqToHom_refl,CategoryTheory.Functor.map_id,Category.id_comp]
  rfl

theorem map_cart :
    (CoGrothendieck.ι (pointPseudo Y) V.left).map (eqToHom (naturalObject φ T x V).symm) ≫
      (quotientPointwiseMap φ).map (cart T V X x) = cart T V Y ((evaluation φ T).obj x) := by
  rw [cart_fiber]
  exact cart_transport T V Y ((evaluation φ T).obj x) _ _

end NcCubic.Paper.RelativeFibre.Descent
