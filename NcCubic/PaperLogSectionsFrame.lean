/- The coefficient frame of 𝒪(t) in the original Serre twisting
sheaf and the tensor-section isomorphism it induces. -/
module
public import NcCubic.PaperLogSectionsAtlas
public import NcCubic.PaperVanishingTrivialize

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite LowTwist
open LowTwist.Variety (res fraction_cross)
open Stacks.AlgebraicGeometry.ProjTrivialization
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  Stacks.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Atlas
variable {A σ ι : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (Z : Atlas 𝒜 ι) (a b : ι)
variable (t : ℕ) {z : ℤ} (hz : (t : ℤ) * ((1 : ℕ) : ℤ) = z)
    {W : (AlgebraicGeometry.Proj 𝒜).Opens} (ha : W ≤ Z.U a) (hb : W ≤ Z.U b)

abbrev line (z : ℤ) : (AlgebraicGeometry.Proj 𝒜).Modules := twistingSheaf 𝒜 z

def generator : Γ(line (𝒜 := 𝒜) z,W) :=
  hz ▸ trivializingSection 𝒜 (Z.degree a) t ha

theorem generator_restrict {V : (AlgebraicGeometry.Proj 𝒜).Opens} (h : V ≤ W) :
    restrict (line (𝒜 := 𝒜) z) h (Z.generator a t hz ha) =
      Z.generator a t hz (h.trans ha) := by
  subst z
  apply Subtype.ext
  funext P
  rfl

theorem generator_change :
    (res ha (Z.ratio a b))^t • Z.generator a t hz ha = Z.generator b t hz hb := by
  subst z
  let u := res ha (Z.ratio a b)
  have h : u ^ (t : ℤ).toNat • Z.generator a t rfl ha =
      u ^ (-(t : ℤ)).toNat • Z.generator b t rfl hb := by
    apply Subtype.ext
    funext P
    change HomogeneousLocalization.val (((Z.ratio a b).1 ⟨P.1,ha P.2⟩)^(t : ℤ).toNat) *
        trivializingFun 𝒜 t ha P =
      HomogeneousLocalization.val (((Z.ratio a b).1 ⟨P.1,ha P.2⟩)^(-(t : ℤ)).toNat) *
        trivializingFun 𝒜 t hb P
    rw [val_pow,val_pow]
    erw [Z.ratio_value a b ⟨P.1,ha P.2⟩]
    exact fraction_cross (M := P.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (ha P.2) (hb P.2) _ _
  simpa [u] using h

def generatorUnit :
    (SheafOfModules.unit ((AlgebraicGeometry.Proj 𝒜).ringCatSheaf.over W)).val ≅
      ((line (𝒜 := 𝒜) ((t : ℤ) * ((1 : ℕ) : ℤ))).over W).val :=
  PresheafOfModules.isoMk
    (fun V => (trivializingEquiv 𝒜 (Z.degree a) t
      ((leOfHom V.unop.hom).trans ha)).toModuleIso)
    (fun {_ _} _ => ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext (funext fun _ => rfl)))

theorem generator_bijection (M : (AlgebraicGeometry.Proj 𝒜).Modules) :
    Function.Bijective (fun s : Γ(M,W) => tmul M (line (𝒜 := 𝒜) z) s
      (Z.generator a t hz ha)) := by
  subst z
  let e : (line (𝒜 := 𝒜) ((t : ℤ) * ((1 : ℕ) : ℤ))).over W ≅
      SheafOfModules.unit ((AlgebraicGeometry.Proj 𝒜).ringCatSheaf.over W) :=
    (SheafOfModules.fullyFaithfulForget _).preimageIso (Z.generatorUnit a t ha).symm
  refine tmul_bijective M _ W e _ ?_
  change (1 : Γ(AlgebraicGeometry.Proj 𝒜,W)) • Z.generator a t rfl ha = _
  exact one_smul _ _

abbrev frame : Γ(line (𝒜 := 𝒜) (t : ℤ),W) := Z.generator a t (by simp) ha

end Atlas

end NcCubic.Paper.Log.Sections
