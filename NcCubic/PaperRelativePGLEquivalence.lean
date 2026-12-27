/- A fully faithful comparison of groupoids whose map on objects is
locally surjective induces an equivalence over the base site. -/
module
public import NcCubic.PolarRelativeFullSections
public import StacksFrontier.CategoryTheory.Sites.Stack.LocallyEssSurjOnFibersComp
public import StacksFrontier.CategoryTheory.Sites.InheritedTopology.FullyFaithfulEquivalence

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open AlgebraicGeometry.Stack RelativeFibre.Descent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {X Y : GroupoidInAlgebraicSpaces C S hS B}
    (f : GroupoidInAlgebraicSpaces.Hom X Y)

theorem covers_pre
    (hl : Presheaf.IsLocallySurjective (BigFppfOver.topology C S hS)
      f.toGroupoidHom.mapObjects) :
    Covers (BigFppfOver.topology C S hS) (pre f) := by
  intro y
  refine ⟨Presheaf.imageSieve f.toGroupoidHom.mapObjects (sectionAt y),
    hl.imageSieve_mem _,?_⟩
  rintro V u ⟨x,hx⟩
  let a := RelativeFibre.Descent.mk X V x
  let z := (pre f).obj a
  have he : sectionAt z = Y.objects.obj.map u.op (sectionAt y) := hx
  have ht : Y.target.hom.app (op (site z)) (arrow (𝟙 z)) = sectionAt z := by
    rw [target_arrow,underlying,(quotientPrestack Y).p.map_id,op_id]
    exact Y.objects.obj.map_id_apply _ _
  obtain ⟨m,hm,-⟩ := exists_morphism (x := z) (y := y) u (arrow (𝟙 z))
    (source_arrow _) (ht.trans he)
  have : (quotientPrestack Y).p.IsHomLift u m :=
    IsHomLift.of_fac' _ _ _ rfl rfl (by
      change underlying m = eqToHom (rfl : V = V) ≫ u ≫ eqToHom (rfl : site y = site y)
      simpa using hm)
  exact ⟨a,m,(presents Y).source.isStronglyCartesian_homLift u m⟩

theorem equivalence_of_cover
    (hf : FullSections f)
    (hl : Presheaf.IsLocallySurjective (BigFppfOver.topology C S hS)
      f.toGroupoidHom.mapObjects) :
    Nonempty (CategoryTheory.Functor.IsEquivalenceOver (quotientStack X).p (quotientStack Y).p
      (quotientStackMap f).toFunctor) := by
  let J := BigFppfOver.topology C S hS
  have ix := presents X
  have iy := presents Y
  have := ix.source.isFibered
  have := iy.source.isFibered
  have := ix.target.isFibered
  have := iy.target.isFibered
  have hi := ix.target.isFibredOneMorphism (eta X).w
  have hj := iy.target.isFibredOneMorphism (eta Y).w
  have hp := iy.source.isFibredOneMorphism (pre f).w
  have hs := iy.target.isFibredOneMorphism (quotientStackMap f).w
  obtain ⟨_,_⟩ := fully_faithful hf
  apply (isEquivalenceOver_iff_locallyEssSurjOnFibers ix.stack iy.stack hs).mpr
  apply (locallyEssSurjOnFibers_comp_iff ix.target.isFibered iy.target.isFibered hi hs J
    ((covers_iff _ _).mp ix.objects)).mp
  apply (locallyEssSurjOnFibers_congr (F := (eta X).comp (quotientStackMap f))
    (G := (pre f).comp (eta Y)) iy.target.isFibered (triangle f)
    (by rintro x _ rfl; exact triangle_vertical f x) J).mpr
  exact (locallyEssSurjOnFibers_comp_iff iy.source.isFibered iy.target.isFibered hp hj J
    ((covers_iff _ _).mp (covers_pre f hl))).mpr ((covers_iff _ _).mp iy.objects)

end NcCubic.Paper.RelativePGL
