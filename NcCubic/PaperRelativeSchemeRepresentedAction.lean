/- Transporting an equivariant functor of points to scheme actions. -/
module
public import NcCubic.PaperRelativeSchemePointAction

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeGroup
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {N : ℕ} [NeZero N] {U : Over Base}

structure Equivariant (N : ℕ) [NeZero N] (U : Over Base) where
  V : Over Base → Type
  action : ∀ X, MulAction (Point N (Global X)) (V X)
  equiv : ∀ X, (X ⟶ U) ≃ V X
  map : ∀ {X Y : Over Base}, (X ⟶ Y) → V Y → V X
  map_comp : ∀ {X Y : Over Base} (f : X ⟶ Y) (x : Y ⟶ U),
    equiv X (f ≫ x) = map f (equiv Y x)
  map_smul : ∀ {X Y : Over Base} (f : X ⟶ Y) (g : Point N (Global Y)) (x : V Y),
    let := action X; let := action Y
    map f (g • x) = Point.base (pull f) g • map f x

attribute [local instance] Equivariant.action

namespace Equivariant
variable (e : Equivariant N U)

def induced : PointAction (object N) U where
  act {T} g x := (e.equiv T).symm (value N T g • e.equiv T x)
  natural {S T} f g x := by
    apply (e.equiv S).injective
    rw [e.map_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply,e.map_comp,value_comp,e.map_smul]
  one {T} x := by rw [map_one,one_smul,Equiv.symm_apply_apply]
  mul g h x := by rw [map_mul,mul_smul,Equiv.apply_symm_apply]

theorem induced_apply {T : Over Base} (g : T ⟶ object N) (x : T ⟶ U) :
    e.equiv T (e.induced.act g x) = value N T g • e.equiv T x :=
  (e.equiv T).apply_symm_apply _

end Equivariant
end NcCubic.Paper.RelativeScheme
