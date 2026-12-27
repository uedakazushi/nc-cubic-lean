/- Structure morphisms for the mixed-weight first-integral diagram,
including the opens of definition of both rational maps. -/
module
public import NcCubic.PaperFibresFactor
public import NcCubic.PaperFibresOrdinaryCoeff

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
open Stacks.AlgebraicGeometry.ProjShared Stacks.AlgebraicGeometry.ProjTwistChain
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.HomogeneousIdeal (quotientGrading quotientMk)
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

section
variable {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (a : ℂ →+* 𝒜 0) (b : ℂ →+* ℬ 0)

theorem degree_zero (h : ∀ r, φ (a r).val = (b r).val) :
    CommRingCat.ofHom a ≫ CommRingCat.ofHom (zeroHom 𝒜 ℬ φ) = CommRingCat.ofHom b := by
  ext r : 2
  exact Subtype.ext ((coe_zeroHom_apply 𝒜 ℬ φ (a r)).trans (h r))

theorem morphism_over (h : ∀ r, φ (a r).val = (b r).val) :
    mapHom 𝒜 ℬ φ ≫ Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom a) =
      (mapDomain 𝒜 ℬ φ).ι ≫ Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom b) := by
  rw [← Category.assoc,mapHom_toSpecZero,Category.assoc,Category.assoc,
    ← Spec.map_comp,degree_zero φ a b h]

theorem everywhere_over (h : ∀ r, φ (a r).val = (b r).val)
    (ht : mapDomain 𝒜 ℬ φ = ⊤) :
    mapHomOfTop 𝒜 ℬ φ ht ≫ Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom a) =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom b) := by
  rw [mapHomOfTop_toSpecZero_assoc,← Spec.map_comp,degree_zero φ a b h]

end

variable {k m K M : ℕ}

def ambientConstants (K M : ℕ) : ℂ →+* homogeneousSubmodule (BlockIndex K M) ℂ 0 where
  toFun a := ⟨C a,isHomogeneous_C _ _⟩
  map_zero' := Subtype.ext (map_zero C)
  map_add' _ _ := Subtype.ext (map_add C _ _)
  map_one' := Subtype.ext (map_one C)
  map_mul' _ _ := Subtype.ext (map_mul C _ _)

def ambientToCoeff (K M : ℕ) : ambient K M ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (ambientConstants K M))

def cubicToCoeff (F : Poly (k+1) m) : cubic F ⟶ Spec (CommRingCat.of ℂ) :=
  Join.inclusion (cubicIdeal F) ≫ ambientToCoeff (k+1) m

theorem integralMap_over (p : Base k m → Poly K M) (hp : Graded p) :
    integralMap p hp ≫ toCoeff k m = (domain p hp).ι ≫ ambientToCoeff K M :=
  morphism_over (gradedMap p hp) (constants k m) (ambientConstants K M)
    (fun r => aeval_C p r)

theorem inclusion_over (k m : ℕ) :
    inclusion k m ≫ toCoeff (k+1) m = toCoeff k m := by
  rw [← base_inclusion]
  exact everywhere_over (gradedRestriction k m) (constants (k+1) m) (constants k m)
    (fun r => aeval_C (inputs k m) r) (base_top k m)

def cubicConstants (F : Poly (k+1) m) : ℂ →+* quotientGrading (cubicIdeal F) 0 :=
  (zeroHom _ _ (quotientMk (cubicIdeal F))).comp (ambientConstants (k+1) m)

theorem cubicConstants_val (F : Poly (k+1) m) (r : ℂ) :
    (cubicConstants F r).val = quotientMk (cubicIdeal F) (C r) :=
  coe_zeroHom_apply _ _ _ _

theorem cubicToCoeff_eq (F : Poly (k+1) m) :
    cubicToCoeff F =
      Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (cubicConstants F)) := by
  rw [cubicToCoeff,← cubic_inclusion]
  exact everywhere_over (quotientMk (cubicIdeal F)) (ambientConstants (k+1) m)
    (cubicConstants F) (fun r => (cubicConstants_val F r).symm) (quotient_top F)

theorem cubicMap_over (F : Poly (k+1) m) {f : Potentials (k+1) m}
    (hf : ∀ s, (f s).IsHomogeneous 3) :
    cubicMap F hf ≫ toCoeff k m = (cubicDomain F hf).ι ≫ cubicToCoeff F := by
  rw [cubicToCoeff_eq]
  refine morphism_over (onCubic F hf) (constants k m) (cubicConstants F) ?_
  intro r
  rw [cubicConstants_val]
  exact congrArg (quotientMk (cubicIdeal F)) (aeval_C (truncated f) r)

end NcCubic.Paper.Fibres.Weighted
