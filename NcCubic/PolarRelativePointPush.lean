/- For every test scheme, the image in the actual group of
automorphisms of the base-changed cubic consists precisely of the
automorphisms preserving the Poisson tensor. -/
module
public import NcCubic.PolarRelativePointPair
public import NcCubic.PaperAutGlobal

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

theorem projective_push (g : D ⟶ AutScheme F) (z : D ⟶ Poisson F) :
    (projectivePairAction hN).act (g ≫ embedding F) (z ≫ inclusion F hN ≫ pairMap hN) =
      SchemeAut.pushed F g z ≫ inclusion F hN ≫ pairMap hN := by
  change (pairFraming hN).act (g ≫ stabilizerMap F ≫ project (n+1))
      (z ≫ inclusion F hN ≫ pairMap hN) =
    (fixedAction F hN).act g z ≫ inclusion F hN ≫ pairMap hN
  rw [← Category.assoc,← Category.assoc z,Framing.equiv,
    ← Category.assoc ((fixedAction F hN).act g z),equivariant]

theorem pairAut_iff (g : D ⟶ AutScheme F) :
    (∃ z : D ⟶ pairAt F hN x, z ≫ pairAut F hN x = g) ↔
    SchemeAut.pushed F g (toPoint D ≫ x) = toPoint D ≫ x := by
  rw [exists_pairAut,specifiedPair,← Category.assoc (toPoint D) x,projective_push]
  exact ⟨fun e => (projective_fibre F hN).hom_ext e (unique _ _),
    fun e => by rw [e]⟩

variable (hd : 5 ≤ n+1)
theorem geometric_pair_iff (φ : (SchemeAut.baseProduct F D).group) :
    (∃ z : D ⟶ pairAt F hN x,
      SchemeAut.allAutomorphisms F hd D (z ≫ pairAut F hN x) = φ) ↔
      SchemeAut.PushesOver F hd φ (toPoint D ≫ x) (toPoint D ≫ x) := by
  obtain ⟨g,rfl⟩ := (SchemeAut.allAutomorphisms F hd D).surjective φ
  rw [← SchemeAut.allAutomorphisms_stabilizer,← pairAut_iff F hN x]
  exact exists_congr (fun z => (SchemeAut.allAutomorphisms F hd D).injective.eq_iff)

end Projective
end NcCubic.Paper.RelativeFibre
