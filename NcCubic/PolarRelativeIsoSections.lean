/- Sections of the isomorphism sheaf over a fixed restriction
are exactly automorphisms in that fibre category. -/
module
public import StacksFrontier.CategoryTheory.Sites.Stack.IsomPresheaf
public import Mathlib.CategoryTheory.Endomorphism

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory Opposite
set_option maxHeartbeats 145000
set_option backward.isDefEq.respectTransparency false


universe v
variable {B E : Type 1} [Category.{0} B] [Category.{v} E] (p : E ⥤ B)
    [p.IsFibered] {T : B} (x : p.Fiber T) (V : Over T)

def isoSections : (p.isomPresheaf x x).obj (op V) ≃
    CategoryTheory.Aut (CategoryTheory.Functor.pullbackFiber p x V.hom) where
  toFun z := by
    let e : CategoryTheory.Functor.pullbackFiber p x V.hom ⟶
        CategoryTheory.Functor.pullbackFiber p x V.hom := z.val
    have : IsIso e := z.property
    exact .of (asIso e)
  invFun z := ⟨z.asIso.hom,by change IsIso _; infer_instance⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := CategoryTheory.Aut.ext (Iso.ext rfl)

end NcCubic.Paper.RelativeFibre.Descent
