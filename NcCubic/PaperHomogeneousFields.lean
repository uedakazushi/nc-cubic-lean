/- Complex linearity and the Lie bracket of actual tangent-sheaf sections,
computed on all open subsets. -/
module
public import NcCubic.PaperToricFields
public import Mathlib.RingTheory.Derivation.Lie

@[expose] public noncomputable section
namespace NcCubic.Paper.VectorFields
open AlgebraicGeometry CategoryTheory Geometry
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)}

abbrev fieldScalars (f : X ⟶ Spec (CommRingCat.of ℂ)) : Module ℂ (Fields f) :=
  Module.compHom (Fields f) (AffineSmoothness.coefficientMap f ⊤)
attribute [local instance] fieldScalars

def relative (D : Fields f) (U : X.Opens) : Der f U :=
  tangentSectionRelativeDerivation f U ((tangentSheaf f).val.map (homOfLE le_top).op D)

theorem relative_apply (D : Fields f) (U : X.Opens) (a : Γ(X,U)) :
    relative D U a = act D U a := rfl

theorem act_add (D E : Fields f) (U : X.Opens) (a : Γ(X,U)) :
    act (D+E) U a = act D U a + act E U a := by
  rw [act,map_add]
  exact tangentEvaluation_add f U _ _ _

theorem act_zero (U : X.Opens) (a : Γ(X,U)) : act (0 : Fields f) U a = 0 := by
  rw [act,map_zero]
  rfl

theorem act_sub (D E : Fields f) (U : X.Opens) (a : Γ(X,U)) :
    act (D-E) U a = act D U a - act E U a := by
  rw [eq_sub_iff_add_eq,← act_add,sub_add_cancel]

theorem act_smul (c : ℂ) (D : Fields f) (U : X.Opens) (a : Γ(X,U)) :
    act (c • D) U a = AffineSmoothness.coefficientMap f U c * act D U a := by
  let h : U ≤ ⊤ := le_top
  have he : X.presheaf.map (homOfLE h).op (AffineSmoothness.coefficientMap f ⊤ c) =
      AffineSmoothness.coefficientMap f U c :=
    congrArg (fun g => g.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))
      (f.appLE_map (show (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ from le_top) (homOfLE h).op)
  have hs := (tangentSheaf f).map_smul (homOfLE h) (AffineSmoothness.coefficientMap f ⊤ c) D
  refine (congrArg (fun t => tangentSectionDerivation f U t a) hs).trans ?_
  rw [he]
  exact tangentEvaluation_smul f U _ _ _

def commDer (D E : Fields f) (U : X.Opens) : Der f U := by
  letI : Algebra ℂ Γ(X,U) := (AffineSmoothness.coefficientMap f U).toAlgebra
  exact ⁅relative D U, relative E U⁆

theorem commDer_apply (D E : Fields f) (U : X.Opens) (a : Γ(X,U)) :
    commDer D E U a = act D U (act E U a) - act E U (act D U a) := by
  let : Algebra ℂ Γ(X,U) := (AffineSmoothness.coefficientMap f U).toAlgebra
  rw [commDer,Derivation.commutator_apply,relative_apply,relative_apply,relative_apply,relative_apply]

def commutator (D E : Fields f) : AffineField f where
  d U := commDer D E U.val
  natural U V h a := by
    simp only [commDer_apply,map_sub,restrict]

theorem commutator_apply (D E : Fields f) (U : X.Opens) (a : Γ(X,U)) :
    act (commutator D E).field U a = act D U (act E U a) - act E U (act D U a) := by
  apply affine_ext
  intro V h
  rw [map_sub,restrict,restrict,restrict,restrict,restrict,AffineField.act_field]
  exact commDer_apply D E V.val _

def ad (D : Fields f) : Fields f →ₗ[ℂ] Fields f where
  toFun E := (commutator D E).field
  map_add' E F := by
    apply fields_ext
    intro U a
    simp only [commutator_apply,act_add,map_add]
    abel
  map_smul' c E := by
    apply fields_ext
    intro U a
    simp only [RingHom.id_apply]
    have hc : act D U.val (AffineSmoothness.coefficientMap f U.val c) = 0 :=
      tangentSectionDerivation_base_appLE f ⊤ U.val le_top
        ((tangentSheaf f).val.map (homOfLE le_top).op D)
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)
    rw [commutator_apply,act_smul,act_smul,act_smul,commutator_apply,
      Derivation.leibniz,hc,smul_zero,add_zero,smul_eq_mul,mul_sub]

theorem ad_apply (D E : Fields f) (U : X.Opens) (a : Γ(X,U)) :
    act (ad D E) U a = act D U (act E U a) - act E U (act D U a) :=
  commutator_apply D E U a

end NcCubic.Paper.VectorFields
