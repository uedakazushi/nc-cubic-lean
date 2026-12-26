/- The hypothesis for homogeneous varieties can use Mathlib's internal
group schemes and action morphisms over Spec ℂ. Their action on every
affine test scheme supplies the algebraic family used in the proof. -/
module
public import NcCubic.PaperHomogeneousProjective
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.GroupTheory.GroupAction.Transitive

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous
open AlgebraicGeometry CategoryTheory Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

abbrev Base := Spec (CommRingCat.of ℂ)

abbrev test (R : Type) [CommRing R] [Algebra ℂ R] : Over Base :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

def testMap (e : R →ₐ[ℂ] S) : test S ⟶ test R :=
  Over.homMk (Spec.map (CommRingCat.ofHom e.toRingHom)) (by
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext c
    exact e.commutes c)

def points (X : Over Base) (R : Type) [CommRing R] [Algebra ℂ R] :
    Point X.hom R ≃ (test R ⟶ X) where
  toFun p := Over.homMk p.hom p.over
  invFun t := ⟨t.left,Over.w t⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem points_map (X : Over Base) (p : Point X.hom R) (e : R →ₐ[ℂ] S) :
    points X S (p.map e) = testMap e ≫ points X R p := rfl

def groupFamily (G X : Over Base) [GrpObj G] [ModObj G X] : Family G.hom X.hom where
  act {R} _ _ t := ((points X R).trans (MulAction.toPerm (points G R t))).trans (points X R).symm
  natural {R S} _ _ _ _ t p e := by
    apply (points X S).injective
    rw [points_map]
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply,MulAction.toPerm_apply,points_map,
      ModObj.comp_smul]

/-- The standard algebraic homogeneous-space hypothesis. An algebraic
group acts transitively on complex points via an action morphism over
the base. -/
def GroupHomogeneous {X : Scheme} (f : X ⟶ Base) : Prop :=
  ∃ (G : Over Base) (_ : LocallyOfFiniteType G.hom) (_ : QuasiCompact G.hom)
    (_ : GrpObj G) (_ : ModObj G (Over.mk f)),
    MulAction.IsPretransitive (test ℂ ⟶ G) (test ℂ ⟶ Over.mk f)

theorem family_transitive (G X : Over Base) [GrpObj G] [ModObj G X]
    [MulAction.IsPretransitive (test ℂ ⟶ G) (test ℂ ⟶ X)] (x : Point X.hom ℂ) :
    (groupFamily G X).RationalTransitive x := by
  intro p
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (test ℂ ⟶ G) (points X ℂ x) (points X ℂ p)
  refine ⟨(points G ℂ).symm g,?_⟩
  apply (points X ℂ).injective
  simp only [Family.orbit,Algebra.ofId_self,Point.map_id,groupFamily,Equiv.trans_apply,
    Equiv.apply_symm_apply,MulAction.toPerm_apply]
  exact hg

theorem closed_point {X : Scheme} (f : X ⟶ Base) [LocallyOfFiniteType f] [Nonempty X] :
    Nonempty (Point f ℂ) := by
  let x : X := Classical.arbitrary _
  obtain ⟨_,⟨U,hU,rfl⟩,h,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (TopologicalSpace.Opens.mem_top x) (⊤ : X.Opens).isOpen
  let V : X.affineOpens := ⟨U,hU⟩
  let : Nonempty V.val := ⟨⟨x,h⟩⟩
  let : Algebra ℂ Γ(X,V.val) := (AffineSmoothness.coefficientMap f V.val).toAlgebra
  let : Algebra.FiniteType ℂ Γ(X,V.val) := Point.finiteType f V
  obtain ⟨e⟩ := specialize Γ(X,V.val)
  exact ⟨(Point.universal f V).map e⟩

theorem GroupHomogeneous.isHomogeneous {X : Scheme} {f : X ⟶ Base}
    [LocallyOfFiniteType f] [Nonempty X] (h : GroupHomogeneous f) : IsHomogeneous f := by
  obtain ⟨G,hg,hq,grp,modG,hs⟩ := h
  obtain ⟨x⟩ := closed_point f
  exact ⟨G.left,G.hom,hg,hq,groupFamily G (Over.mk f),x,family_transitive G (Over.mk f) x⟩

end NcCubic.Paper.Homogeneous
