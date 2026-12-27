/- In nonnegative degree the chosen trivializing section of the
Serre sheaf is the restriction of the corresponding homogeneous
power, interpreted as a global section. -/
module
public import NcCubic.PaperLogSectionsFrame
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwistSectionRing

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections.Atlas
open AlgebraicGeometry CategoryTheory Opposite LowTwist
open Stacks.AlgebraicGeometry.ProjTrivialization
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  Stacks.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {A σ ι : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (Z : Atlas 𝒜 ι) (a : ι) (t : ℕ)

def power : 𝒜 t := ⟨Z.x a ^ t,by simpa using SetLike.pow_mem_graded t (Z.degree a)⟩

theorem generator_value {z : ℤ} (hz : (t : ℤ) * ((1 : ℕ) : ℤ) = z)
    (P : ProjectiveSpectrum.basicOpen 𝒜 (Z.x a)) :
    (Z.generator a t hz le_rfl).1 P = trivializingFun 𝒜 (t : ℤ)
      (show ProjectiveSpectrum.basicOpen 𝒜 (Z.x a) ≤ ProjectiveSpectrum.basicOpen 𝒜 (Z.x a)
        from le_rfl) P := by
  subst z
  rfl

theorem frame_degree :
    Z.frame a t le_rfl =
      restrict (line (𝒜 := 𝒜) t) (show Z.U a ≤ ⊤ from le_top)
        (degreeSection 𝒜 t (Z.power a t)) := by
  apply Subtype.ext
  funext P
  refine (Z.generator_value a t (by simp) P).trans ?_
  change Localization.mk (Z.x a ^ (t : ℤ).toNat)
      (⟨Z.x a ^ (-(t : ℤ)).toNat, _⟩ : P.1.asHomogeneousIdeal.toIdeal.primeCompl) =
    Localization.mk (Z.x a ^ t) (1 : P.1.asHomogeneousIdeal.toIdeal.primeCompl)
  congr 1
  simp

end NcCubic.Paper.Log.Sections.Atlas
