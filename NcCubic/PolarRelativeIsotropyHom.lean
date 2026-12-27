/- The inclusion of stabilizers is a morphism of group schemes. -/
module
public import NcCubic.PolarRelativeIsotropyGroup

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme Stacks.Groupoids CartesianMonoidalCategory Opposite
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

namespace Geometric
variable {T G U V : Over Base} [GrpObj G] {a : PointAction G U} {b : PointAction G V}
    (f : PointAction.Map a b) (x : T ⟶ U) (hf : f.group = 𝟙 G)

def groupArrow : groupScheme a x ⟶ groupScheme b (x ≫ f.objects) :=
  Over.homMk (map (G := a.groupoid) (H := b.groupoid) x f.hom).left
    (congrArg (fun k => k.left) (map_projection (G := a.groupoid) (H := b.groupoid) x f.hom))

include hf in
theorem sectionEquiv_arrow {D : Over T.left} (z : D ⟶ groupScheme a x) :
    sectionEquiv b (x ≫ f.objects) D (z ≫ groupArrow f x) =
      Subgroup.inclusion (fixes_le f x (testMap D) hf) (sectionEquiv a x D z) :=
  induced_inclusion f x (testMap D) hf (asSections a x D z)

private theorem hom_from_values {S : Scheme.{0}} {A B : Over S} [GrpObj A] [GrpObj B]
    (u : A ⟶ B) (ho : ∀ D, (1 : D ⟶ A) ≫ u = 1)
    (hm : ∀ {D} (v w : D ⟶ A), (v * w) ≫ u = (v ≫ u) * (w ≫ u)) : IsMonHom u where
  one_hom := by
    have e := ho (𝟙_ (Over S))
    rw [Hom.one_def,Hom.one_def,toUnit_unique (toUnit _) (𝟙 _),Category.id_comp,
      Category.id_comp] at e
    exact e
  mul_hom := by
    rw [← show fst A A * snd A A = μ[A] by rw [Hom.mul_def,lift_fst_snd,Category.id_comp],
      hm,Hom.mul_def]
    congr 1

include hf in
theorem is_group_hom : IsMonHom (groupArrow f x) := by
  apply hom_from_values
  · intro D
    apply (sectionEquiv b (x ≫ f.objects) D).injective
    rw [sectionEquiv_arrow f x hf,map_one,map_one,map_one]
  intro D v w
  apply (sectionEquiv b (x ≫ f.objects) D).injective
  rw [sectionEquiv_arrow f x hf,map_mul,map_mul,map_mul,sectionEquiv_arrow f x hf,
    sectionEquiv_arrow f x hf]

end Geometric
end NcCubic.Paper.RelativeFibre
