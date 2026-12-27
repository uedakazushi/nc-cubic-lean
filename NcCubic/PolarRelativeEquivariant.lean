/- Compatibility of the action on the fibre with the projective
action used to define the fixed stack. The identity for constant sections
extends to arbitrary sections of the constant group by descent. -/
module
public import NcCubic.PolarRelativeOrbit
public import NcCubic.PolarRelativeFibre

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeAction RelativeScheme RelativeGroup JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open CartesianMonoidalCategory
open ProjectiveAut (group Poisson)
variable {n : ℕ} (F : Equation (n + 1) ℂ) (hN : 0 < n + 1) {S T : Over Base}

def pointsAction (G U : Over Base) [GrpObj G] [ModObj G U] : PointAction G U where
  act g x := g • x
  natural f g x := ModObj.comp_smul f g x
  one x := one_smul _ x
  mul g h x := mul_smul g h x

def fixedAction : PointAction (AutScheme F) (Poisson F) :=
  let := constantGroupSchemeModObj (Poisson F) (ProjectiveAut.act F hN)
  pointsAction (AutScheme F) (Poisson F)

theorem fixed_constant (p : group F) (x : T ⟶ Poisson F) :
    (fixedAction F hN).act (SchemeAut.sectionOf T p) x =
      x ≫ (ProjectiveAut.act F hN p).asIso.hom :=
  constantGroupSchemePoint_smul _ _ _ _

theorem fixed_tensor (p : group F) (x : T ⟶ Poisson F) :
    (poissonValue F T ((fixedAction F hN).act (SchemeAut.sectionOf T p) x)).val =
      Change.tensor (Change.base (algebraMap ℂ (Global T)) (ProjectiveAut.lift F p))
        (poissonValue F T x).val := by
  rw [fixed_constant]
  change (solutions F.form (hom _ _ (x ≫ affineMap (ProjectiveAut.action F p).toAlgHom))).val = _
  rw [hom_post]
  exact ProjectiveAut.action_eval _ _ _

theorem pair_constant (p : group F) (x : T ⟶ Poisson F) :
    pair F ((fixedAction F hN).act (SchemeAut.sectionOf T p) x) =
      value _ T (SchemeAut.sectionOf T p ≫ stabilizerMap F) • pair F x := by
  apply Subtype.ext
  apply Prod.ext
  · rw [Couple.smul_fst,stabilizer_value]
    exact (embed_fixes F _).symm
  · rw [stabilizer_constant,Couple.change]
    exact fixed_tensor F hN _ _

theorem equivariant_constant (p : group F) (x : T ⟶ Poisson F) :
    (fixedAction F hN).act (SchemeAut.sectionOf T p) x ≫ inclusion F hN =
      (pairAction hN).act (SchemeAut.sectionOf T p ≫ stabilizerMap F) (x ≫ inclusion F hN) := by
  rw [← cancel_mono (totalInc hN),inclusion_comp,pairAction_inc,inclusion_comp]
  apply (valuePair (n + 1) T).injective
  rw [value_fullPair,value_pair_act,value_fullPair,pair_constant]

theorem equivariant (g : T ⟶ AutScheme F) (x : T ⟶ Poisson F) :
    (fixedAction F hN).act g x ≫ inclusion F hN =
      (pairAction hN).act (g ≫ stabilizerMap F) (x ≫ inclusion F hN) := by
  apply SchemeAut.on_sections g
  intro V f p hp
  rw [← Category.assoc,PointAction.natural,PointAction.natural,← Category.assoc,
    ← Category.assoc,hp,equivariant_constant]

end NcCubic.Paper.RelativeFibre
