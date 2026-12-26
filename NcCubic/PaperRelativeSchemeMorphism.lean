/- Equivariant maps give morphisms between the corresponding
groupoid schemes. -/
module
public import NcCubic.PaperRelativeSchemeGroupoid
public import StacksFrontier.AlgebraicGeometry.GroupScheme.Pullback

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme.PointAction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit CartesianMonoidalCategory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
variable {G H U V : Over Base} [GrpObj G] [GrpObj H]

structure Map (a : PointAction G U) (b : PointAction H V) where
  group : G ⟶ H
  objects : U ⟶ V
  one : ∀ (T : Over Base), (1 : T ⟶ G) ≫ group = 1
  mul : ∀ {T : Over Base} (x y : T ⟶ G), (x*y) ≫ group = (x ≫ group) * (y ≫ group)
  equivariant : ∀ {T : Over Base} (g : T ⟶ G) (x : T ⟶ U),
    a.act g x ≫ objects = b.act (g ≫ group) (x ≫ objects)

variable {a : PointAction G U} {b : PointAction H V} (f : Map a b)

def Map.arrows : G ⊗ U ⟶ H ⊗ V := lift (fst G U ≫ f.group) (snd G U ≫ f.objects)

theorem Map.source : f.arrows ≫ snd H V = snd G U ≫ f.objects := lift_snd _ _
theorem Map.first : f.arrows ≫ fst H V = fst G U ≫ f.group := lift_fst _ _
theorem Map.target : f.arrows ≫ b.target = a.target ≫ f.objects :=
  (b.target_lift _ _).trans (f.equivariant _ _).symm

def Map.hom : Stacks.Groupoids.GroupoidScheme.Hom a.groupoid b.groupoid where
  mapObjects := f.objects
  mapArrows := f.arrows
  map_source := f.source
  map_target := f.target
  map_identity := by
    change f.objects ≫ lift 1 (𝟙 V) = lift 1 (𝟙 U) ≫ f.arrows
    rw [comp_lift,MonObj.comp_one,Category.comp_id,arrows,comp_lift,lift_fst_assoc,
      lift_snd_assoc,Category.id_comp,f.one]
  map_comp T x y w w' := by
    change T ⟶ G ⊗ U at x y
    change x ≫ snd G U = y ≫ a.target at w
    change (x ≫ f.arrows) ≫ snd H V = (y ≫ f.arrows) ≫ b.target at w'
    change (pullback.lift x y w ≫ a.compose) ≫ f.arrows =
      pullback.lift (x ≫ f.arrows) (y ≫ f.arrows) w' ≫ b.compose
    rw [a.compose_lift,b.compose_lift]
    rw [Category.assoc,Category.assoc,Category.assoc,first,source,arrows,comp_lift,
      lift_fst_assoc,lift_snd_assoc,f.mul,Category.assoc,Category.assoc,Category.assoc]

def same (a : PointAction G U) (b : PointAction G V) (p : U ⟶ V)
    (h : ∀ {T : Over Base} (g : T ⟶ G) (x : T ⟶ U), a.act g x ≫ p = b.act g (x ≫ p)) :
    Map a b where
  group := 𝟙 _
  objects := p
  one _ := Category.comp_id _
  mul _ _ := by simp
  equivariant g x := by rw [Category.comp_id,h]

end NcCubic.Paper.RelativeScheme.PointAction
