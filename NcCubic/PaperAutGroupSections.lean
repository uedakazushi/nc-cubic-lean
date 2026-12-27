/- The constant stabilizer and the projective stabilizer on arbitrary
complex schemes. Multiplication is compared on the finite decomposition
of the test scheme induced by the two sections. -/
module
public import NcCubic.PaperAutGroupPieces

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Family RelativeScheme
open SchemeOrbit (Base)
open ProjectiveAut (group groupMap constant)
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ) {S T : Over Base}

local instance : Finite (group F) := ProjectiveAut.finite_group F (Nat.succ_pos n)

abbrev Sections (T : Over Base) := T ⟶ SchemeOrbit.Constant (group F)

abbrev projective (T : Over Base) := group (F.base (algebraMap ℂ (Global T)))

def projectiveMap (f : S ⟶ T) : projective F T →* projective F S :=
  groupChange _ _ (pull f).toRingHom (Constant.form_map F (pull f))

theorem projectiveMap_val (f : S ⟶ T) (p : projective F T) :
    (projectiveMap F f p).val = Matrix.ProjGenLinGroup.map (pull f).toRingHom p.val :=
  groupChange_val _ _ _ _ p

def sectionEquiv (T : Over Base) : Sections F T ≃ projective F T :=
  (labels T).trans (constant F (Nat.succ_pos n) (Global T))

theorem sectionEquiv_comp (f : S ⟶ T) (p : Sections F T) :
    sectionEquiv F S (f ≫ p) = projectiveMap F f (sectionEquiv F T p) := by
  apply Subtype.ext
  rw [projectiveMap_val]
  simp only [sectionEquiv,Equiv.trans_apply,labels_comp,ProjectiveAut.constant_comp]

theorem sectionEquiv_symm_comp (f : S ⟶ T) (p : projective F T) :
    f ≫ (sectionEquiv F T).symm p = (sectionEquiv F S).symm (projectiveMap F f p) := by
  apply (sectionEquiv F S).injective
  rw [sectionEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem sectionEquiv_const (T : Over Base) (g : group F) :
    sectionEquiv F T (sectionOf T g) = groupMap F (algebraMap ℂ (Global T)) g := by
  apply Subtype.ext
  rw [sectionEquiv,Equiv.trans_apply,labels_sectionOf]
  exact Constant.constant_value F (Global T) g

theorem sectionEquiv_mul (T : Over Base) (p q : Sections F T) :
    sectionEquiv F T (p*q) = sectionEquiv F T p * sectionEquiv F T q := by
  apply (sectionEquiv F T).symm.injective
  rw [Equiv.symm_apply_apply]
  apply on_pairs p q
  intro V f g k hg hk
  rw [MonObj.comp_mul,hg,hk,sectionOf_mul,sectionEquiv_symm_comp,map_mul,
    ← sectionEquiv_comp,← sectionEquiv_comp,hg,hk,sectionEquiv_const,sectionEquiv_const,
    ← map_mul,← sectionEquiv_const,Equiv.symm_apply_apply]

/-- Natural identification over all complex test schemes. -/
def groupEquiv (T : Over Base) : Sections F T ≃* projective F T where
  toEquiv := sectionEquiv F T
  map_mul' := sectionEquiv_mul F T

theorem groupEquiv_natural (f : S ⟶ T) (p : Sections F T) :
    (groupEquiv F S (f ≫ p)).val =
      Matrix.ProjGenLinGroup.map (pull f).toRingHom (groupEquiv F T p).val :=
  (congrArg Subtype.val (sectionEquiv_comp F f p)).trans (projectiveMap_val F f _)

theorem groupEquiv_constant (T : Over Base) (g : group F) :
    groupEquiv F T (sectionOf T g) = groupMap F (algebraMap ℂ (Global T)) g :=
  sectionEquiv_const F T g

end NcCubic.Paper.SchemeAut
