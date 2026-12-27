/- A full morphism of categories fibred in groupoids is injective
on field-valued point classes. This uses only the cartesian lifting
property and works before any choice of an algebraic stack model. -/
module
public import NcCubic.PolarRelativeFullStack
public import NcCubic.PolarRelativeAtlasPoint

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open AlgebraicGeometry.Space (schemeSiteObject schemeSiteMap)
open AlgebraicGeometry.Stack
open StackQuotient (Suitable)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Functor SchemeOrbit

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}

theorem points_injective {U V : BasedCategory.{1,1} (BigFppfOver C S hS)}
    (hU : U.p.IsFiberedInGroupoids) (hV : V.p.IsFiberedInGroupoids)
    (f : U ⥤ᵇ V) (hf : f.toFunctor.Full) :
    Function.Injective (Stack.pointsMap C S hS _ hU hV f) := by
  intro a b
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  intro he
  obtain ⟨r,⟨φ⟩,⟨ψ⟩⟩ := (class_eq_class_iff_hasCommonExtension C S hS V hV
    (fieldValuedPointMap C S hS U f x) (fieldValuedPointMap C S hS U f y)).mp he
  let g := eqToHom r.over.symm ≫ V.p.map φ ≫ eqToHom ((f.w_obj x.obj).trans x.over)
  obtain ⟨z,χ,hχ⟩ := hU.exists_lift g x.obj x.over
  let t : FieldValuedPoint C S hS U :=
    ⟨r.carrier,r.base,r.isSpec,z,IsHomLift.domain_eq U.p g χ⟩
  have hφ : V.p.IsHomLift g φ :=
    IsHomLift.of_fac _ _ _ r.over ((f.w_obj x.obj).trans x.over) rfl
  have hcart : V.p.IsStronglyCartesian g φ := hV.isStronglyCartesian_homLift g _
  have hχ' : V.p.IsHomLift g (f.map χ) :=
    (isHomLift_map_iff_of_comp_eq U.p V.p f.toFunctor f.w g χ).mpr hχ
  obtain ⟨u,-⟩ := IsStronglyCartesian.universal_property V.p g φ
    (𝟙 r.base) g (Category.id_comp g).symm (f.map χ)
  obtain ⟨d,-⟩ := hf.map_surjective (u ≫ ψ)
  exact (class_eq_class_iff_hasCommonExtension C S hS U hU x y).mpr ⟨t,⟨χ⟩,⟨d⟩⟩

theorem mapPoints_injective {X Y : GroupoidScheme Base}
    (hX : Suitable C X) (hY : Suitable C Y) {f : X.Hom Y} (hf : FullyFaithful f) :
    Function.Injective (mapPoints hX hY f) :=
  points_injective hX.fibred hY.fibred _ (full_stack_map hX hY hf).1

end NcCubic.Paper.RelativeFibre
