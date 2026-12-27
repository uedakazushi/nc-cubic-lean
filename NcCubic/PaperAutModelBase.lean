/- The maps used in restricting relative automorphisms are cartesian,
and the restricted automorphism is characterized by its commutative
square with the original automorphism. -/
module
public import NcCubic.PaperAutModelMap

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Model
open AlgebraicGeometry CategoryTheory
open SchemeOrbit (Base)
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {X S T : Over Base} (P : Model X T) (Q : Model X S) (f : S ⟶ T)

def transfer : Q.total ⟶ P.total :=
  P.join Q.image (Q.param ≫ f)

@[reassoc] theorem transfer_image : P.transfer Q f ≫ P.image = Q.image :=
  P.join_image _ _

@[reassoc] theorem transfer_param : P.transfer Q f ≫ P.param = Q.param ≫ f :=
  P.join_param _ _

theorem cartesian :
    IsPullback (P.transfer Q f).left Q.param.left P.param.left f.left := by
  apply IsPullback.of_right _ (congrArg Over.Hom.left (P.transfer_param Q f)) P.cart
  rw [← Over.comp_left,P.transfer_image,Over.w]
  exact Q.cart

theorem restrict_transfer (φ : P.group) :
    Q.arrow (P.restrict Q f φ) ≫ P.transfer Q f = P.transfer Q f ≫ P.arrow φ := by
  apply P.equal
  · rw [Category.assoc,transfer_image,Category.assoc]
    have h := P.atPoint_restrict Q f φ Q.image Q.param
    rw [atPoint,join_self,Category.id_comp] at h
    exact h
  · rw [Category.assoc,transfer_param,arrow_param_assoc,Category.assoc,arrow_param,transfer_param]

theorem restrict_iff (φ : P.group) (ψ : Q.group) :
    P.restrict Q f φ = ψ ↔ Q.arrow ψ ≫ P.transfer Q f = P.transfer Q f ≫ P.arrow φ := by
  constructor
  · rintro rfl
    exact P.restrict_transfer Q f φ
  · intro h
    have ht := congrArg Over.Hom.left ((P.restrict_transfer Q f φ).trans h.symm)
    have hp := congrArg Over.Hom.left ((Q.arrow_param (P.restrict Q f φ)).trans (Q.arrow_param ψ).symm)
    apply Aut.ext
    apply Iso.ext
    exact Over.OverMorphism.ext ((P.cartesian Q f).hom_ext ht hp)

end NcCubic.Paper.SchemeAut.Model
