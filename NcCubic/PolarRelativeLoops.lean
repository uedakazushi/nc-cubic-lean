/- Recovering the loops of a presented object from the stack's
isomorphism sheaf. The Yoneda comparison follows Stacks 044V in
AxiomMath/Stacks, StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/
QuotientStackSquares/IsomorphismSheaf.lean, revision
5ed82d14634e8d9576bb844c7bd4e3da66d450e7 (Apache License 2.0). -/
module
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.IsomorphismSheaf

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 235000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}


variable (G : GroupoidInAlgebraicSpaces C S hS B) (T : BigFppfOver C S hS)
    (x : G.objects.obj.obj (op T)) (V : Over T)

abbrev Loops := {r : G.arrows.obj.obj (op V.left) //
  G.source.hom.app _ r = G.objects.obj.map V.hom.op x ∧
  G.target.hom.app _ r = G.objects.obj.map V.hom.op x}

def loopRead (s : (arrowFiberOver G T x x).obj (op V)) : Loops G T x V := by
  refine ⟨arrowFiberOverSectionArrow G T x x V s,?_,?_⟩
  all_goals
    have e := congrArg (fun q => q.app (op V.left) s.1)
      (pullback.condition (f := prod.lift (yonedaEquiv.symm x) (yonedaEquiv.symm x))
        (g := prod.lift G.target.hom G.source.hom))
  · have h := congrArg ((prod.snd (X := G.objects.obj) (Y := G.objects.obj)).app (op V.left)) e
    simp only [← NatTrans.comp_app_apply, Category.assoc, prod.lift_snd] at h
    change _ = (yonedaEquiv.symm x).app (op V.left) V.hom
    simpa only [NatTrans.comp_app_apply,arrowFiberOverSectionArrow,s.2,NatTrans.id_app,
      types_id_apply] using h.symm
  have h := congrArg ((prod.fst (X := G.objects.obj) (Y := G.objects.obj)).app (op V.left)) e
  simp only [← NatTrans.comp_app_apply, Category.assoc, prod.lift_fst] at h
  change _ = (yonedaEquiv.symm x).app (op V.left) V.hom
  simpa only [NatTrans.comp_app_apply,arrowFiberOverSectionArrow,s.2,NatTrans.id_app,
    types_id_apply] using h.symm

theorem loopRead_bijective : Function.Bijective (loopRead G T x V) := by
  refine ⟨fun _ _ h => arrowFiberOverSectionArrow_injective G T x x V (congrArg Subtype.val h),?_⟩
  intro r
  let pair := prod.lift (yonedaEquiv.symm x) (yonedaEquiv.symm x)
  let ends := prod.lift G.target.hom G.source.hom
  have e : yoneda.map V.hom ≫ pair = yonedaEquiv.symm r.val ≫ ends := by
    apply prod.hom_ext
    all_goals
      simp only [pair,ends,Category.assoc,prod.lift_fst,prod.lift_snd]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp,yonedaEquiv_comp,yonedaEquiv_yoneda_map,Equiv.apply_symm_apply]
    · exact r.property.2.symm
    exact r.property.1.symm
  let z := pullback.lift _ _ e
  refine ⟨⟨yonedaEquiv z,?_⟩,Subtype.ext ?_⟩
  · change (pullback.fst pair ends).app (op V.left) (yonedaEquiv z) = V.hom
    rw [← yonedaEquiv_comp,pullback.lift_fst,yonedaEquiv_yoneda_map]
  change (pullback.snd pair ends).app (op V.left) (yonedaEquiv z) = r.val
  rw [← yonedaEquiv_comp,pullback.lift_snd,Equiv.apply_symm_apply]

def loopEquiv : (arrowFiberOver G T x x).obj (op V) ≃ Loops G T x V :=
  Equiv.ofBijective _ (loopRead_bijective G T x V)

theorem loop_natural {W : Over T} (f : W ⟶ V) (z : (arrowFiberOver G T x x).obj (op V)) :
    (loopEquiv G T x W ((arrowFiberOver G T x x).map f.op z)).val =
      G.arrows.obj.map f.left.op (loopEquiv G T x V z).val := by
  have e := NatTrans.naturality_apply
    (pullback.snd (prod.lift (yonedaEquiv.symm x) (yonedaEquiv.symm x))
      (prod.lift G.target.hom G.source.hom)) f.left.op z.1
  exact e

end NcCubic.Paper.RelativeFibre.Descent
