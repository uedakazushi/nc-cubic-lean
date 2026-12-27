/- Serre pullback along a graded quotient, calculated on homogeneous
sections. Use the comparison on the domain of the graded map, then
the canonical identification of this domain with the whole Proj.
Cf. StacksFrontier, ProjMapTwistDegreeSection/Basic.lean
(Apache-2.0), here factored through a general section formula. -/
module
public import NcCubic.PaperLogSectionsPullDescent
public import StacksFrontier.AlgebraicGeometry.Limits.ProjGradedSurjection01N0
public import StacksFrontier.AlgebraicGeometry.ProjTwistMono.Assembly
public import StacksFrontier.AlgebraicGeometry.ProjTwistTheta.DegreeSection
public import StacksFrontier.AlgebraicGeometry.RelativeProj.Comparison
public import StacksFrontier.AlgebraicGeometry.RelativeProjChain.EventualSurjective

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections.Pullback
open AlgebraicGeometry CategoryTheory Filter
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjShared Stacks.AlgebraicGeometry.ProjTwistChain
open Stacks.AlgebraicGeometry.ProjTwistCompare Stacks.AlgebraicGeometry.ProjTwistTheta
open Stacks.AlgebraicGeometry.RelativeProj Stacks.AlgebraicGeometry.RelativeProjChain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {A B σ τ : Type} [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  (ψ : 𝒜 →+*ᵍ ℬ) (hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ)
  (hs : Function.Surjective (ψ : A → B)) (hg : Algebra.adjoin (𝒜 0) (𝒜 1 : Set A) = ⊤)

include hs in
theorem pieces_surjective : ∀ᶠ d : ℕ in atTop, Function.Surjective (ψ.gradedAddHom d) :=
  Eventually.of_forall fun d => Proj.gradedAddHom_surjective_of_surjective ψ hs d

include hs in
theorem whole : mapDomain 𝒜 ℬ ψ = ⊤ :=
  mapDomain_eq_top_of_eventually_surjective 𝒜 ℬ ψ (pieces_surjective ψ hs)

def liftMap : AlgebraicGeometry.Proj ℬ ⟶ (mapDomain 𝒜 ℬ ψ).toScheme :=
  (Scheme.topIso _).inv ≫ ((AlgebraicGeometry.Proj ℬ).isoOfEq (whole ψ hs).symm).hom

theorem retract : liftMap ψ hs ≫ (mapDomain 𝒜 ℬ ψ).ι = 𝟙 (AlgebraicGeometry.Proj ℬ) := by
  rw [liftMap,Category.assoc]
  exact topIso_inv_isoOfEq_hom_ι 𝒜 ℬ ψ (whole ψ hs)

theorem factor : liftMap ψ hs ≫ mapHom 𝒜 ℬ ψ = AlgebraicGeometry.Proj.map ψ hψ := by
  rw [liftMap,Category.assoc]
  exact mapHomOfTop_eq_map 𝒜 ℬ ψ hψ (whole ψ hs)

def serreIso (z : ℤ) :
    (Scheme.Modules.pullback (AlgebraicGeometry.Proj.map ψ hψ)).obj (twistingSheaf 𝒜 z) ≅
      twistingSheaf ℬ z := by
  letI := Stacks.AlgebraicGeometry.ProjTwistMono.isIso_projMapData_twistMap 𝒜 ℬ ψ
    (pieces_surjective ψ hs) hg z
  exact descend _ (liftMap ψ hs) _ _ (factor ψ hψ hs) (retract ψ hs)
    (asIso ((projMapData 𝒜 ℬ ψ).twistMap z))

theorem serreIso_degree (n : ℕ) (a : 𝒜 n) :
    sectionMap (AlgebraicGeometry.Proj.map ψ hψ) (serreIso ψ hψ hs hg n).hom ⊤
      (degreeSection 𝒜 n a) = degreeSection ℬ n ⟨ψ a,ψ.map_mem a.2⟩ := by
  let _ := Stacks.AlgebraicGeometry.ProjTwistMono.isIso_projMapData_twistMap 𝒜 ℬ ψ
    (pieces_surjective ψ hs) hg n
  exact descend_apply _ (liftMap ψ hs) _ _ (factor ψ hψ hs) (retract ψ hs)
    (asIso ((projMapData 𝒜 ℬ ψ).twistMap n)) _ _ (twistMap_degreeSection 𝒜 ℬ ψ n a)

end NcCubic.Paper.Log.Sections.Pullback
