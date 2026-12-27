/- Closure of the geometric arrow condition under identities, composition
and inverse over arbitrary complex algebras. The operations are those on
the actual scheme isomorphisms and pull back along every change of base. -/
module
public import NcCubic.PolarMovingGeometric
public import NcCubic.PolarMovingTest

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family RelativePGL
open SchemeAut (over)
open RelativePGL.LinearChange (Pushes)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    {X Y Z : Representative (n+1) A} (hN : 5 ≤ n+1)

namespace PairIso

def refl (X : Representative (n+1) A) : PairIso X X :=
  ⟨Iso.refl _,((Induces.refl X.equation).pushes_iff hN _ _).mpr (Change.tensor_one _)⟩

include hN in
theorem pushes_trans [IsLocalRing A] (u : PairIso X Y) (v : PairIso Y Z) :
    Pushes X.equation Z.equation (u.val ≪≫ v.val)
      (X.equation.bivector X.tensor) (Z.equation.bivector Z.tensor) := by
  obtain ⟨g,hg⟩ := local_linear hN _ _ u.val
  obtain ⟨k,hk⟩ := local_linear hN _ _ v.val
  apply ((hg.trans hk).pushes_iff hN _ _).mpr
  rw [Change.tensor_mul,(hg.pushes_iff hN _ _).mp u.property,(hk.pushes_iff hN _ _).mp v.property]

def trans (u : PairIso X Y) (v : PairIso Y Z) : PairIso X Z := by
  refine ⟨u.val ≪≫ v.val,(pushes_iff_local _ _ _).mpr ?_⟩
  intro B _ _ _ f
  rw [baseIso,change_trans X.equation Y.equation _ (Y.equation.base f.toRingHom)
    f.toRingHom rfl rfl Z.equation _ rfl]
  exact pushes_trans hN (u.base f) (v.base f)

include hN in
theorem pushes_symm [IsLocalRing A] (u : PairIso X Y) :
    Pushes Y.equation X.equation u.val.symm
      (Y.equation.bivector Y.tensor) (X.equation.bivector X.tensor) := by
  obtain ⟨g,hg⟩ := local_linear hN _ _ u.val
  apply (hg.symm.pushes_iff hN _ _).mpr
  rw [← (hg.pushes_iff hN _ _).mp u.property,← Change.tensor_mul,inv_mul_cancel,Change.tensor_one]

def symm (u : PairIso X Y) : PairIso Y X := by
  refine ⟨u.val.symm,(pushes_iff_local _ _ _).mpr ?_⟩
  intro B _ _ _ f
  rw [baseIso,change_symm]
  exact pushes_symm hN (u.base f)

theorem refl_val (X : Representative (n+1) A) :
    (refl hN X).val = Iso.refl _ := rfl

theorem trans_val (u : PairIso X Y) (v : PairIso Y Z) :
    (u.trans hN v).val = u.val ≪≫ v.val := rfl

theorem symm_val (u : PairIso X Y) :
    (u.symm hN).val = u.val.symm := rfl

theorem base_refl (X : Representative (n+1) A) (f : A →ₐ[ℂ] B) :
    (refl hN X).base f = refl hN (X.base f.toRingHom) := by
  apply Subtype.ext
  rw [base_val,refl_val,refl_val,baseIso]
  apply change_eq
  exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem base_trans (u : PairIso X Y) (v : PairIso Y Z) (f : A →ₐ[ℂ] B) :
    (u.trans hN v).base f = (u.base f).trans hN (v.base f) := by
  apply Subtype.ext
  rw [base_val,trans_val,trans_val,base_val,base_val]
  exact change_trans _ _ _ _ _ rfl rfl _ _ rfl _ _

theorem base_symm (u : PairIso X Y) (f : A →ₐ[ℂ] B) :
    (u.symm hN).base f = (u.base f).symm hN :=
  Subtype.ext (change_symm _ _ _ _ _ rfl rfl _)

end PairIso

variable [IsLocalRing A]

theorem pairEquiv_symm_point (u : PairIso X Y) {g : Change (n+1) A}
    (hg : Induces u.val g) :
    ((pairEquiv hN X Y).symm u).val = Point.change g :=
  (pairEquiv_iff hN _ _ hg).mp (Equiv.apply_symm_apply _ _)

theorem pairEquiv_symm_one (X : Representative (n+1) A) :
    ((pairEquiv hN X X).symm (PairIso.refl hN X)).val = 1 :=
  pairEquiv_symm_point hN _ (Induces.refl _)

theorem pairEquiv_symm_mul (u : PairIso X Y) (v : PairIso Y Z) :
    ((pairEquiv hN X Z).symm (u.trans hN v)).val =
      ((pairEquiv hN Y Z).symm v).val * ((pairEquiv hN X Y).symm u).val := by
  obtain ⟨g,hg⟩ := local_linear hN _ _ u.val
  obtain ⟨k,hk⟩ := local_linear hN _ _ v.val
  rw [pairEquiv_symm_point hN _ (hg.trans hk),Point.change_mul,
    pairEquiv_symm_point hN u hg,pairEquiv_symm_point hN v hk]

theorem pairEquiv_symm_inv (u : PairIso X Y) :
    ((pairEquiv hN Y X).symm (u.symm hN)).val = ((pairEquiv hN X Y).symm u).val⁻¹ := by
  obtain ⟨g,hg⟩ := local_linear hN _ _ u.val
  rw [pairEquiv_symm_point hN _ hg.symm,Point.change_inv,pairEquiv_symm_point hN u hg]

end NcCubic.Paper.Moving
