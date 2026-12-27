/- The complex structures on the projective parameter spaces and
their coefficient charts. -/
module
public import NcCubic.PaperRelativePGLCoordinates

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family
open MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} (d : Coeff N)

def constants (N : ℕ) : ℂ →+* coeffGrading N 0 where
  toFun a := ⟨C a,(mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ _)⟩
  map_zero' := Subtype.ext (map_zero C)
  map_add' _ _ := Subtype.ext (map_add C _ _)
  map_one' := Subtype.ext (map_one C)
  map_mul' _ _ := Subtype.ext (map_mul C _ _)

def structureMap (N : ℕ) : projective N ⟶ Base :=
  Proj.toSpecZero (coeffGrading N) ≫ Spec.map (CommRingCat.ofHom (constants N))

abbrev Projective (N : ℕ) : Over Base := Over.mk (structureMap N)
abbrev Cubics (N : ℕ) : Over Base :=
  RelativeScheme.openObject (X := Projective N) (smoothProjective N)
abbrev Pairs (N : ℕ) : Over Base :=
  Over.mk (Incidence.poissonProjection N ≫ (Cubics N).hom)

def forgetPairs (N : ℕ) : Pairs N ⟶ Cubics N :=
  Over.homMk (Incidence.poissonProjection N) rfl

theorem coeffIncl_eq :
    coeffIncl d = Spec.map (CommRingCat.ofHom (coeffEquiv d).toRingHom) ≫
      Proj.awayι (coeffGrading N) (X d) (coeff_degree d) Nat.one_pos := by
  rw [coeffIncl,coeffIso,Iso.trans_inv,Category.assoc,Proj.basicOpenIsoSpec_inv_ι]
  rfl

theorem constant_frac (a : ℂ) :
    fromZeroRingHom (coeffGrading N) (Submonoid.powers (X d)) (constants N a) =
      DegreeOneChart.dehom (coeffGrading N) (coeff_degree d) (C a) := by
  rw [DegreeOneChart.dehom_of_mem _ _ (a := C a) (n := 0) (constants N a).property]
  apply val_injective
  change Localization.mk (C a) 1 = Localization.mk (C a) ⟨X d ^ 0,_⟩
  congr 1

theorem coeffIncl_structure : coeffIncl d ≫ structureMap N = (affine (BaseRing d)).hom := by
  rw [coeffIncl_eq,structureMap,Category.assoc,Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  change Spec.map _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (BaseRing d)))
  congr 2
  apply RingHom.ext
  intro a
  rw [RingHom.comp_apply,RingHom.comp_apply,constant_frac]
  exact (coeffEquiv_dehom d _).trans (eval₂Hom_C _ _ _)

def coefficientChart : affine (BaseRing d) ⟶ Projective N :=
  Over.homMk (coeffIncl d) (coeffIncl_structure d)

end NcCubic.Paper.RelativePGL
