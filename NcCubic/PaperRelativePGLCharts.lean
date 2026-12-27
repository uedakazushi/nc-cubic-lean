/- Functorial evaluation on a degree-one homogeneous chart. -/
module
public import NcCubic.PaperThickeningChart
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL.Charts
open AlgebraicGeometry CategoryTheory HomogeneousLocalization DegreeOneChart
variable {A B D σ : Type} [CommRing A] [CommRing B] [CommRing D]
  [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  {s : A} (hs : s ∈ 𝒜 1)

def atUnit (f : A →+* B) (h : IsUnit (f s)) : Away 𝒜 s →+* B :=
  (Localization.awayLift f s h).comp (algebraMap (Away 𝒜 s) (Localization.Away s))

theorem atUnit_homogeneous (f : A →+* B) (h : IsUnit (f s)) {v : B} (hv : f s * v = 1)
    {n : ℕ} {p : A} (hp : p ∈ 𝒜 n) :
    atUnit 𝒜 f h (dehom 𝒜 hs p) = f p * v ^ n := by
  rw [dehom_of_mem 𝒜 hs hp,atUnit,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
    Away.val_mk,Localization.awayLift_mk _ _ _ v hv]

theorem atUnit_one (f : A →+* B) (h : f s = 1) (p : A) :
    atUnit 𝒜 f (h.symm ▸ isUnit_one) (dehom 𝒜 hs p) = f p := by
  induction p using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | @homogeneous i a =>
    rw [atUnit_homogeneous _ _ _ _ (v := 1) (by rw [h,mul_one]) a.property,one_pow,mul_one]

theorem atUnit_comp (f : A →+* B) (g : B →+* D) (h : IsUnit (g (f s))) :
    (Localization.awayLift g (f s) h).comp ((Localization.awayMap f s).comp
      (algebraMap (Away 𝒜 s) (Localization.Away s))) =
        atUnit 𝒜 (g.comp f) h := by
  rw [← RingHom.comp_assoc,atUnit]
  congr 1
  apply IsLocalization.ringHom_ext (M := Submonoid.powers s)
  ext i
  simp [Localization.awayLift,Localization.awayMap,IsLocalization.Away.map,
    IsLocalization.Away.lift]

theorem atUnit_post (f : A →+* B) (g : B →+* D) (h : IsUnit (f s)) :
    g.comp (atUnit 𝒜 f h) = atUnit 𝒜 (g.comp f) (h.map g) := by
  rw [atUnit,← RingHom.comp_assoc,atUnit]
  congr 1
  apply IsLocalization.ringHom_ext (M := Submonoid.powers s)
  ext i
  simp [Localization.awayLift,IsLocalization.Away.lift]

end NcCubic.Paper.RelativePGL.Charts
