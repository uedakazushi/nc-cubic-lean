/- The zero scheme of the actual Fermat bivector on the original
threefold, with the two component maps to the block projective space. -/
module
public import NcCubic.PaperThreefoldPoisson
public import NcCubic.PaperThreefoldZeros
public import NcCubic.PaperDegeneracyCanonical

@[expose] public noncomputable section
namespace NcCubic.Paper.Threefold
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Geometry DegeneracySupport
open Geometry.CotangentCoordinates (ambientProjection)
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Fibres.Weighted.Coordinates (ambientIso)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
attribute [local instance] MvPolynomial.gradedAlgebra

section
variable {A B : Scheme} (Y : Option (Fin 1) → Scheme) (a : A ≅ Y (some 0)) (b : B ≅ Y none)

private def binaryLeg : ∀ i, Y i ⟶ (A ⨿ B)
  | none => b.inv ≫ coprod.inr
  | some ⟨0,_⟩ => a.inv ≫ coprod.inl
  | some ⟨_+1,h⟩ => by omega

private def binaryIso : (A ⨿ B) ≅ ∐ Y where
  hom := coprod.desc (a.hom ≫ Sigma.ι Y (some 0)) (b.hom ≫ Sigma.ι Y none)
  inv := Sigma.desc (binaryLeg Y a b)
  hom_inv_id := by
    apply coprod.hom_ext <;> simp [binaryLeg]
  inv_hom_id := by
    apply Sigma.hom_ext
    rintro (_ | i)
    · simp [binaryLeg]
    obtain rfl := Fin.eq_zero i
    simp [binaryLeg]

end

def blocks : BlockData equation :=
  ⟨1,2,by decide,rfl,basis,potentials,degree_block,in_basis⟩

theorem tensor_blocks : tensor = blocks.tensor :=
  (LinearEquiv.symm_apply_eq _).mp ((hasBlockTrivector_iff_exterior tensor basis).mp block)

local instance smoothOriginal : Smooth (j ≫ projToSpecCoeff ℂ (3+1)) := smooth

theorem original : ∃! τ : AlgebraicBivector (ambientProjection 4),
    Extends (n := 4) j τ bivector ∧ (∀ τ', Extends (n := 4) j τ' bivector → τ' = τ) ∧
      BivectorSatisfiesJacobi _ τ ∧ OriginalData (n := 3) (F := equation) j bivector blocks τ planes := by
  unfold bivector
  rw [tensor_blocks]
  exact support_from_blocks (n := 3) (by decide) j equation_ne degree ideal_eq blocks planes

abbrev zeros := Bondal.powerIdeal bivector 0
abbrev intoBlocks := zeros.subschemeι ≫ j ≫ (ambientIso basis).inv

theorem original_image : intoBlocks.ker = zeroSheaf := by
  obtain ⟨_,⟨_,_,_,h⟩,_⟩ := original
  exact h.cubic_image 0

/-- The morphism from the two explicit schemes is unique over the original
closed immersion followed by the change of projective coordinates. -/
theorem original_zero :
    ∃! e : (E₀ ⨿ unionScheme) ≅ zeros.subscheme,
      coprod.inl ≫ e.hom ≫ intoBlocks = immersion ∧
      coprod.inr ≫ e.hom ≫ intoBlocks = decompose.hom ≫ FermatThickening.inclusion Z := by
  obtain ⟨_,⟨_,_,_,ho⟩,_⟩ := original
  obtain ⟨e,⟨_,hf⟩,_⟩ := ho.cubic_zero
  obtain ⟨a,ha⟩ := elliptic_component
  obtain ⟨c,hc⟩ := residual_component
  let Y := fun i => (parts planes residualSheaf i).subscheme
  let d := binaryIso Y a (decompose ≪≫ c) ≪≫ e
  have hd : coprod.inl ≫ d.hom ≫ intoBlocks = immersion ∧
      coprod.inr ≫ d.hom ≫ intoBlocks = decompose.hom ≫ FermatThickening.inclusion Z := by
    have hl : Sigma.ι Y (some 0) ≫ e.hom ≫ intoBlocks = E.subschemeι := (hf (some (0 : Fin 1))).2
    have hr : Sigma.ι Y none ≫ e.hom ≫ intoBlocks = residualSheaf.subschemeι := (hf none).2
    constructor
    · simp only [d,binaryIso,Iso.trans_hom,Category.assoc,coprod.inl_desc_assoc,hl,ha]
    · simp only [d,binaryIso,Iso.trans_hom,Category.assoc,coprod.inr_desc_assoc,hr,hc]
  refine ⟨d,hd,?_⟩
  intro f h
  apply Iso.ext
  apply (cancel_mono intoBlocks).mp
  apply coprod.hom_ext
  · exact h.1.trans hd.1.symm
  · exact h.2.trans hd.2.symm

end NcCubic.Paper.Threefold
