/- The pointwise group law of the isotropy scheme. On every
test scheme over a point, it represents the subgroup of elements
fixing the given object. -/
module
public import NcCubic.PolarRelativeIsotropyMap

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeScheme Stacks.Groupoids CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace Geometric
variable {T D E G U : Over Base} [GrpObj G] (a : PointAction G U) (x : T ⟶ U) (u : D ⟶ T)

abbrev Sections := {z : D ⟶ isotropy a.groupoid x // z ≫ projection a.groupoid x = u}

def fixes : Subgroup (D ⟶ G) where
  carrier := {g | a.act g (u ≫ x) = u ≫ x}
  one_mem' := a.one _
  mul_mem' {g h} hg hh := by
    change a.act g (u ≫ x) = _ at hg
    change a.act h (u ≫ x) = _ at hh
    change a.act (g*h) (u ≫ x) = _
    rw [a.mul,hh,hg]
  inv_mem' {g} hg := by
    change a.act g (u ≫ x) = _ at hg
    change a.act g⁻¹ (u ≫ x) = _
    exact (congrArg (a.act g⁻¹) hg.symm).trans (by rw [← a.mul,inv_mul_cancel,a.one])

def relation (z : Sections a x u) : D ⟶ G ⊗ U := z.val ≫ arrow a.groupoid x

theorem relation_snd (z : Sections a x u) : relation a x u z ≫ snd G U = u ≫ x := by
  change (z.val ≫ arrow a.groupoid x) ≫ a.groupoid.source = _
  rw [Category.assoc,source,← Category.assoc,z.property]

theorem relation_target (z : Sections a x u) : relation a x u z ≫ a.target = u ≫ x := by
  change (z.val ≫ arrow a.groupoid x) ≫ a.groupoid.target = _
  rw [Category.assoc,target,← Category.assoc,z.property]

def read (z : Sections a x u) : fixes a x u :=
  ⟨relation a x u z ≫ fst G U, by
    have h := relation_target a x u z
    rw [a.target_apply,relation_snd] at h
    exact h⟩

theorem read_injective : Function.Injective (read a x u) := by
  intro z w e
  apply Subtype.ext
  apply pullback.hom_ext
  · refine CartesianMonoidalCategory.hom_ext _ _ (congrArg Subtype.val e) ?_
    exact (relation_snd a x u z).trans (relation_snd a x u w).symm
  exact z.property.trans w.property.symm

theorem read_surjective : Function.Surjective (read a x u) := by
  intro m
  have hm : a.act m.val (u ≫ x) = u ≫ x := m.property
  have e : lift m.val (u ≫ x) ≫ endpoints a.groupoid = u ≫ lift x x := by
    change lift m.val (u ≫ x) ≫ lift (snd G U) a.target = _
    rw [comp_lift,comp_lift,lift_snd,a.target_lift,hm]
  refine ⟨⟨pullback.lift _ _ e,pullback.lift_snd _ _ _⟩,Subtype.ext ?_⟩
  change (pullback.lift _ _ e ≫ pullback.fst _ _) ≫ fst G U = _
  rw [pullback.lift_fst,lift_fst]

def equiv : Sections a x u ≃ fixes a x u :=
  Equiv.ofBijective (read a x u) ⟨read_injective a x u,read_surjective a x u⟩

def restrict (z : Sections a x u) (k : E ⟶ D) : Sections a x (k ≫ u) :=
  ⟨k ≫ z.val,by rw [Category.assoc,z.property]⟩

theorem natural (z : Sections a x u) (k : E ⟶ D) :
    (equiv a x (k ≫ u) (restrict a x u z k)).val = k ≫ (equiv a x u z).val := by
  change ((k ≫ z.val) ≫ arrow a.groupoid x) ≫ fst G U =
    k ≫ (z.val ≫ arrow a.groupoid x) ≫ fst G U
  simp only [Category.assoc]

end Geometric
end NcCubic.Paper.RelativeFibre
