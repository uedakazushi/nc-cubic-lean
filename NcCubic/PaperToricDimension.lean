/- Each nonempty affine open of an integral scheme locally of finite type
over ℂ has the full dimension, computed in the common function field. -/
module
public import NcCubic.PaperToricPoints
public import Mathlib.AlgebraicGeometry.FunctionField
public import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField
public import StacksFrontier.Topology.Dimension.OpenCover

@[expose] public noncomputable section
namespace NcCubic.Paper.Point
open AlgebraicGeometry CategoryTheory Geometry
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))

theorem finiteType [LocallyOfFiniteType f] (U : X.affineOpens) :
    letI : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
    Algebra.FiniteType ℂ Γ(X,U.val) :=
  (f.finiteType_appLE (isAffineOpen_top _) U.property le_top).comp
    (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv.surjective)

variable [IsIntegral X]

abbrev functionAlgebra : Algebra ℂ X.functionField :=
  ((X.presheaf.germ ⊤ (genericPoint X) (TopologicalSpace.Opens.mem_top _)).hom.comp (AffineSmoothness.coefficientMap f ⊤)).toAlgebra

theorem functionTower (U : X.Opens) [Nonempty U] :
    letI : Algebra ℂ Γ(X,U) := (AffineSmoothness.coefficientMap f U).toAlgebra
    letI : Algebra ℂ X.functionField := functionAlgebra f
    IsScalarTower ℂ Γ(X,U) X.functionField := by
  let : Algebra ℂ Γ(X,U) := (AffineSmoothness.coefficientMap f U).toAlgebra
  let : Algebra ℂ X.functionField := functionAlgebra f
  apply IsScalarTower.of_algebraMap_eq
  intro c
  have hx : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have he : f.appLE ⊤ ⊤ le_top ≫ X.presheaf.germ ⊤ (genericPoint X) (TopologicalSpace.Opens.mem_top _) =
      f.appLE ⊤ U le_top ≫ X.germToFunctionField U := by
    rw [← X.presheaf.germ_res (homOfLE (show U ≤ ⊤ from le_top)) (genericPoint X) hx,
      ← Category.assoc, Scheme.Hom.appLE_map]
  exact congrArg (fun g => g.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) he

theorem ring_dimension [LocallyOfFiniteType f] (U : X.affineOpens) [Nonempty U.val] :
    letI : Algebra ℂ X.functionField := functionAlgebra f
    ringKrullDim Γ(X,U.val) = (Cardinal.toENat (Algebra.trdeg ℂ X.functionField) : WithBot ℕ∞) := by
  let : Algebra ℂ Γ(X,U.val) := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  let : Algebra ℂ X.functionField := functionAlgebra f
  let : IsScalarTower ℂ Γ(X,U.val) X.functionField := functionTower f U.val
  let : Algebra.FiniteType ℂ Γ(X,U.val) := finiteType f U
  let : IsFractionRing Γ(X,U.val) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U.val U.property
  exact (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{0,0,0,0} ℂ
    Γ(X,U.val) X.functionField).1

include f in
theorem dimension_le [LocallyOfFiniteType f] (U : X.affineOpens) [Nonempty U.val] :
    topologicalKrullDim X ≤ ringKrullDim Γ(X,U.val) := by
  apply topologicalKrullDim_le_of_isOpen_cover
    (fun V : {V : X.affineOpens // Nonempty V.val} => (V.val.val : Set X))
    (fun V => V.val.val.isOpen)
  · intro x
    obtain ⟨_,⟨V,hV,rfl⟩,hxV,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (TopologicalSpace.Opens.mem_top x) (⊤ : X.Opens).isOpen
    exact ⟨⟨⟨V,hV⟩,⟨⟨x,hxV⟩⟩⟩,hxV⟩
  · intro V
    let : Nonempty V.val.val := V.property
    have he : topologicalKrullDim V.val.val = ringKrullDim Γ(X,V.val.val) :=
      (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso V.val.property.isoSpec).isHomeomorph).trans
        (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
    exact (he.trans ((ring_dimension f V.val).trans (ring_dimension f U).symm)).le

end NcCubic.Paper.Point
