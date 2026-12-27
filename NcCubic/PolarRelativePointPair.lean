/- For a Poisson structure on a chosen cubic, the group map from
the stack of pairs to the automorphism group of that cubic has image
the stabilizer of the corresponding projective pair. -/
module
public import NcCubic.PolarRelativePointIso

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme RelativePGL CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] autGrp ptGrp

namespace Projective
open Geometric
open ProjectiveAut (Poisson)
variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 0 < n+1)
    (x : pt ⟶ Poisson F) {D : Over Base}

abbrev pairAt := atBase (projectivePairAction hN) (specifiedPair F hN x)
abbrev cubicAt := atBase (projectiveAction hN) (specifiedPair F hN x ≫ forgetPairs (n+1))
abbrev cubicIso : cubicAt F hN x ≅ AutScheme F :=
  isotropyIso F hN _ (specifiedPair_forget F hN x)

def forgetAt : pairAt F hN x ⟶ cubicAt F hN x :=
  groupArrow (forgetProjective hN) (specifiedPair F hN x)

instance forgetAt_isMonHom : IsMonHom (forgetAt F hN x) :=
  is_group_hom (forgetProjective hN) (specifiedPair F hN x) rfl

theorem forget_read (z : D ⟶ pairAt F hN x) :
    readCoord (projectiveAction hN) (specifiedPair F hN x ≫ forgetPairs (n+1)) D
      (z ≫ forgetAt F hN x) =
    readCoord (projectivePairAction hN) (specifiedPair F hN x) D z := by
  have e := sectionEquiv_arrow (forgetProjective hN) (specifiedPair F hN x) rfl z
  exact congrArg ((forgetTest D).hom ≫ ·) (congrArg Subtype.val e)

def pairAut : pairAt F hN x ⟶ AutScheme F :=
  forgetAt F hN x ≫ (cubicIso F hN x).hom

instance pairAut_isMonHom : IsMonHom (pairAut F hN x) := by
  unfold pairAut
  infer_instance

theorem pairAut_read (z : D ⟶ pairAt F hN x) :
    (z ≫ pairAut F hN x) ≫ embedding F =
      readCoord (projectivePairAction hN) (specifiedPair F hN x) D z := by
  rw [pairAut,← Category.assoc]
  have e := asAut_coord F hN (specifiedPair F hN x ≫ forgetPairs (n+1))
    (specifiedPair_forget F hN x) (z ≫ forgetAt F hN x)
  exact e.trans (forget_read F hN x z)

theorem exists_pairAut (g : D ⟶ AutScheme F) :
    (∃ z : D ⟶ pairAt F hN x, z ≫ pairAut F hN x = g) ↔
      (projectivePairAction hN).act (g ≫ embedding F) (toPoint D ≫ specifiedPair F hN x) =
        toPoint D ≫ specifiedPair F hN x := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [pairAut_read]
    exact read_mem _ _ z
  intro hg
  obtain ⟨z,hz⟩ := read_surj (projectivePairAction hN) (specifiedPair F hN x)
    (g ≫ embedding F) hg
  have := embedding_mono F
  exact ⟨z,(cancel_mono (embedding F)).mp ((pairAut_read F hN x z).trans hz)⟩

instance pairAut_mono : Mono (pairAut F hN x) where
  right_cancellation {D} z w h := by
    apply read_inj (projectivePairAction hN) (specifiedPair F hN x) D
    rw [← pairAut_read,← pairAut_read,h]

end Projective
end NcCubic.Paper.RelativeFibre
