/- A change of representative of an object conjugates the
automorphism sheaf, compatibly with its multiplication. -/
module
public import NcCubic.PolarRelativeIsoSections
public import StacksFrontier.CategoryTheory.Sites.Descent.IsStack.PullbackFiberHom

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor Opposite
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

universe v
variable {B E : Type 1} [Category.{0} B] [Category.{v} E] {p : E ⥤ B}
    [p.IsFibered] {T : B} {x y : p.Fiber T} (i : x ≅ y) (V : Over T)

theorem restrict_hom {U V : Over T} (h : U ⟶ V) (u : x ⟶ y) :
    morRestrict p x y h (pullbackFiberHom u V.hom) = pullbackFiberHom u U.hom := by
  apply pullbackFiberHom_uniq
  rw [morRestrict_fac,pullbackFiberHom_fac,← Category.assoc,pullbackFiberMap_fac]

def conjAut : CategoryTheory.Aut (pullbackFiber p x V.hom) ≃*
    CategoryTheory.Aut (pullbackFiber p y V.hom) :=
  CategoryTheory.Aut.autMulEquivOfIso (pullbackFiberIso i V.hom)

theorem conjAut_hom (z : CategoryTheory.Aut (pullbackFiber p x V.hom)) :
    (conjAut i V z).asIso.hom = pullbackFiberHom i.inv V.hom ≫ z.asIso.hom ≫
      pullbackFiberHom i.hom V.hom := rfl

def conjSections : (p.isomPresheaf x x).obj (op V) ≃
    (p.isomPresheaf y y).obj (op V) :=
  (isoSections p x V).trans ((conjAut i V).toEquiv.trans (isoSections p y V).symm)

def conjPresheaf : p.isomPresheaf x x ≅ p.isomPresheaf y y := by
  refine NatIso.ofComponents (fun V => (conjSections i V.unop).toIso) ?_
  intro V W f
  ext z
  apply Subtype.ext
  change (pullbackFiberHom i.inv W.unop.hom ≫ morRestrict p x x f.unop z.val ≫
      pullbackFiberHom i.hom W.unop.hom) =
    morRestrict p y y f.unop (pullbackFiberHom i.inv V.unop.hom ≫ z.val ≫
      pullbackFiberHom i.hom V.unop.hom)
  rw [morRestrict_comp_hom,morRestrict_comp_hom,restrict_hom,restrict_hom]

theorem conjPresheaf_hom (z : (p.isomPresheaf x x).obj (op V)) :
    ((conjPresheaf i).hom.app (op V) z).val = pullbackFiberHom i.inv V.hom ≫ z.val ≫
      pullbackFiberHom i.hom V.hom := rfl

end NcCubic.Paper.RelativeFibre.Descent
