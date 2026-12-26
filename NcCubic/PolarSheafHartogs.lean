/- Hartogs extension on the punctured spectrum in the integral case.
Restricting to D(r) gives a denominator which is a power of r. The
regular pair supplied by depth two removes these denominators. -/
module
public import NcCubic.PolarTuple
public import StacksFrontier.AlgebraicGeometry.Divisors.PuncturedSpectrumAffineCriterion

@[expose] public noncomputable section
namespace NcCubic.Paper.Polar
open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open Stacks.Divisors
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [CommRing A] [IsLocalRing A] [IsDomain A]

theorem denominator (s : Γ(Spec (.of A),puncturedSpectrum A)) (r : A) (hr : r ∈ maximalIdeal A) :
    ∃ (k : ℕ) (a : A), algebraMap A Γ(Spec (.of A),puncturedSpectrum A) a = r^k • s := by
  by_cases h0 : r = 0
  · exact ⟨1,0,by simp [h0]⟩
  let D : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen r
  have : Nonempty D := ⟨⟨⟨⊥,inferInstance⟩,h0⟩⟩
  let i : D ⟶ puncturedSpectrum A := homOfLE (basicOpen_le_puncturedSpectrum hr)
  let f := ((Spec (.of A)).presheaf.map i.op).hom
  have hinj : Function.Injective f := map_injective_of_isIntegral _ i
  have : IsLocalization.Away r Γ(Spec (.of A),D) := StructureSheaf.IsLocalization.to_basicOpen A r
  obtain ⟨⟨a,⟨_,k,rfl⟩⟩,he⟩ := IsLocalization.surj (M := Submonoid.powers r) (f s)
  refine ⟨k,a,hinj ?_⟩
  rw [Algebra.smul_def,map_mul,mul_comm]
  exact he.symm

theorem hartogs (hd : (2 : ℕ∞) ≤ Module.depth A (maximalIdeal A) A) :
    Function.Bijective (algebraMap A Γ(Spec (.of A),puncturedSpectrum A)) := by
  obtain ⟨r,hr,h0⟩ := regular_element hd
  let U := puncturedSpectrum A
  have : Nonempty U := ⟨⟨⟨⊥,inferInstance⟩,basicOpen_le_puncturedSpectrum hr h0⟩⟩
  let f := Algebra.linearMap A Γ(Spec (.of A),U)
  have hinj : Function.Injective f :=
    (map_injective_of_isIntegral (Spec (.of A)) (homOfLE (show U ≤ ⊤ from le_top))).comp
      (StructureSheaf.algebraMap_obj_top_bijective (R := A)).injective
  have htor : ∀ z : Γ(Spec (.of A),U), (∀ x ∈ maximalIdeal A, ∃ k : ℕ, x^k • z = 0) → z = 0 := by
    intro z hz
    obtain ⟨k,hk⟩ := hz r hr
    rw [Algebra.smul_def] at hk
    exact (mul_eq_zero.mp hk).resolve_left
      (fun he => pow_ne_zero k h0 (hinj (he.trans (map_zero f).symm)))
  refine ⟨hinj,fun s => ?_⟩
  exact ResidualZero.Hartogs.saturated hd f hinj htor s (fun x hx => denominator s x hx)

variable (A) in
abbrev puncturedScalars : A →+* Γ((puncturedSpectrum A).toScheme,⊤) :=
  (puncturedSpectrum A).ι.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom

theorem bijective_puncturedScalars (hd : (2 : ℕ∞) ≤ Module.depth A (maximalIdeal A) A) :
    Function.Bijective (puncturedScalars A) := by
  let e := (puncturedSpectrum A).topIso.symm.commRingCatIsoToRingEquiv
  have he : (puncturedScalars A : A → _) =
      e ∘ algebraMap A Γ(Spec (.of A),puncturedSpectrum A) := by
    funext a
    change (puncturedSpectrum A).ι.appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      (puncturedSpectrum A).topIso.inv
        ((Spec (.of A)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of A)).inv a))
    rw [Scheme.Opens.ι_appTop,Scheme.Opens.topIso_inv]
    rfl
  rw [he]
  exact e.bijective.comp (hartogs hd)

omit [IsDomain A] in
theorem mem_basicOpen_puncturedScalars (x : (puncturedSpectrum A).toScheme) (a : A) :
    x ∈ (puncturedSpectrum A).toScheme.basicOpen (puncturedScalars A a) ↔
      a ∉ ((puncturedSpectrum A).ι x).asIdeal := by
  change x ∈ (puncturedSpectrum A).toScheme.basicOpen
    ((puncturedSpectrum A).ι.app ⊤ ((Scheme.ΓSpecIso (.of A)).inv a)) ↔ _
  rw [← Scheme.Hom.preimage_basicOpen,basicOpen_eq_of_affine]
  rfl

end NcCubic.Paper.Polar
