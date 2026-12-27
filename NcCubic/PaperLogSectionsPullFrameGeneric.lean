/- The canonical Serre isomorphism along a graded surjection
preserves coordinate frames. -/
module
public import NcCubic.PaperLogSectionsPullDegree
public import NcCubic.PaperLogSectionsPullTwist

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections.Atlas
open AlgebraicGeometry CategoryTheory LowTwist Pullback
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance_reducible] ProjectiveSpectrum.top
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B σ τ I : Type} [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (Z : Atlas 𝒜 I)
  (ψ : 𝒜 →+*ᵍ ℬ) (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ)
  (hs : Function.Surjective (ψ : A → B)) (hg : Algebra.adjoin (𝒜 0) (𝒜 1 : Set A) = ⊤)
  (hc : ⨆ a, Proj.basicOpen ℬ (ψ (Z.x a)) = ⊤) (a : I) (t : ℕ)

def image : Atlas ℬ I :=
  ⟨fun b => ψ (Z.x b),fun b => ψ.map_mem (Z.degree b),hc⟩

theorem serre_power :
    sectionMap (AlgebraicGeometry.Proj.map ψ hψ) (serreIso ψ hψ hs hg t).hom ⊤
      (degreeSection 𝒜 t (Z.power a t)) =
      degreeSection ℬ t ((Z.image ψ hc).power a t) :=
  (serreIso_degree ψ hψ hs hg t (Z.power a t)).trans
    (congrArg (degreeSection ℬ t) (Subtype.ext (map_pow ψ (Z.x a) t)))

theorem serre_frame :
    sectionMap (AlgebraicGeometry.Proj.map ψ hψ) (serreIso ψ hψ hs hg t).hom (Z.U a)
      (Z.frame a t le_rfl) = (Z.image ψ hc).frame a t le_rfl := by
  refine (congrArg (sectionMap (AlgebraicGeometry.Proj.map ψ hψ) (serreIso ψ hψ hs hg t).hom
    (Z.U a)) (Z.frame_degree a t)).trans ?_
  refine (sectionMap_res (AlgebraicGeometry.Proj.map ψ hψ) (serreIso ψ hψ hs hg t).hom
    (show Z.U a ≤ ⊤ from le_top) (degreeSection 𝒜 t (Z.power a t))).symm.trans ?_
  refine (congrArg (restrict (line (𝒜 := ℬ) t)
    (show (Z.image ψ hc).U a ≤ ⊤ from le_top)) (Z.serre_power ψ hψ hs hg hc a t)).trans ?_
  exact ((Z.image ψ hc).frame_degree a t).symm

structure TwistComparison (Z : Atlas 𝒜 I) (Y : Atlas ℬ I)
    (i : AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜) (t : ℕ) where
  over : ∀ a : I, i ⁻¹ᵁ Z.U a ≤ Y.U a
  iso : (Scheme.Modules.pullback i).obj (line (𝒜 := 𝒜) t) ≅ line (𝒜 := ℬ) t
  frame : ∀ a : I, sectionMap i iso.hom (Z.U a) (Z.frame a t le_rfl) =
    Y.frame a t (over a)

def comparison : TwistComparison Z (Z.image ψ hc) (AlgebraicGeometry.Proj.map ψ hψ) t where
  over _ := le_rfl
  iso := serreIso ψ hψ hs hg t
  frame b := Z.serre_frame ψ hψ hs hg hc b t

end NcCubic.Paper.Log.Sections.Atlas
