/- Resolve arrows between two lifts to a framed atlas in any small
algebraic model of a relative quotient, over an arbitrary affine test
scheme in the site. The same proof treats cubics and pairs. -/
module
public import NcCubic.PaperRelativeArrowsModel
public import NcCubic.PaperRelativePGLLocalObjects
public import NcCubic.PaperRelativePGLStacks

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeArrows.Families
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme RelativePGL
open AlgebraicGeometry.Stack Stacks.Groupoids RelativeFibre.Descent
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {C : BigFppfSite.{0}} {N : ℕ} [NeZero N] {U V T : Over Base}
    {a : PointAction (RelativeGroup.object N) U} {p : U ⟶ V}
    (D : Framing a p) (h : StackQuotient.Suitable C D.action.groupoid)
    (b : Model (quotientStack h.realization)) (ht : C.Contains T.left)

abbrev atSite (x : T ⟶ U) : Space.schemeSiteObject C h.base (X := T) ht ⟶ h.objectSite :=
  Space.schemeSiteMap C h.base (X := T) (Y := V) ht h.objects (x ≫ p)

abbrev term (x : T ⟶ U) := obj D.action h b (atSite D h ht x)

variable [IsAffine T.left]

def coordinates (x y : T ⟶ U) :
    (term D h b ht x ⟶ term D h b ht y) ≃
      {m : Point N (Global T) // Arrow m (D.read T x) (D.read T y)} :=
  (actionEquiv D.action h (atSite D h ht x) (atSite D h ht y) b).trans
    (Equiv.subtypeEquiv (value N T).toEquiv fun m => D.act_iff (T := T) m x y)

variable {x y z : T ⟶ U}

theorem coordinates_comp (r : term D h b ht x ⟶ term D h b ht y)
    (t : term D h b ht y ⟶ term D h b ht z) :
    (coordinates D h b ht x z (r ≫ t)).val =
      (coordinates D h b ht y z t).val * (coordinates D h b ht x y r).val := by
  change value N T (actionEquiv D.action h (atSite D h ht x) (atSite D h ht z) b (r ≫ t)).val = _
  rw [action_comp,map_mul]
  rfl

theorem coordinates_id (x : T ⟶ U) :
    (coordinates D h b ht x x (𝟙 _)).val = 1 := by
  let f := 𝟙 (term D h b ht x)
  apply mul_right_cancel (b := (coordinates D h b ht x x f).val)
  rw [← coordinates_comp,one_mul,Category.id_comp]

theorem coordinates_inv (r : term D h b ht x ≅ term D h b ht y) :
    (coordinates D h b ht y x r.inv).val = (coordinates D h b ht x y r.hom).val⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← coordinates_comp,Iso.hom_inv_id,coordinates_id]

end NcCubic.Paper.RelativeArrows.Families
