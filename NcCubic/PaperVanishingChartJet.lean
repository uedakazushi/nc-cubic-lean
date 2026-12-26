/- Pulling sections on a normalized chart back to a cone point or to
a first-order tangent vector at that point. -/
module

public import NcCubic.PaperVanishingRatio
public import NcCubic.PaperVanishingJet

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open MvPolynomial TrivSqZeroExt
open Geometry.AffineSmoothness (coefficientMap)
variable {r n : ℕ} {Z : Variety r n}
    (x : Z.Point) (a : Idx r) (ha : x.coord a ≠ 0) {v : Vec r} (hv : v ∈ tangent x)

def cJet : Z.R a →+* Jet :=
  (Ideal.Quotient.lift (ResidualZero.slice Z.ideal a) _
    (jetPoly_slice x a ha hv)).comp (Z.normEquiv a).symm.toRingHom

def cEv : Z.R a →+* ℂ :=
  (Ideal.Quotient.lift (ResidualZero.slice Z.ideal a) _
    (eval_slice (normal x a ha) (normal_a x a ha))).comp (Z.normEquiv a).symm.toRingHom

theorem cJet_map (f : S r) : cJet x a ha hv (Z.sectionsMap a f) =
    jetPoly (normal x a ha).coord (dn x a v) f := by
  simp [cJet,sectionsMap]
  rfl

theorem cEv_map (f : S r) : cEv x a ha (Z.sectionsMap a f) =
    eval (normal x a ha).coord f := by
  simp [cEv,sectionsMap]
  rfl

theorem cJet_coeff (z : ℂ) :
    cJet x a ha hv (coefficientMap Z.proj (Z.U a) z) = inl z := by
  rw [← Z.sections_coeff,cJet_map,jetPoly_C]

theorem cEv_coeff (z : ℂ) :
    cEv x a ha (coefficientMap Z.proj (Z.U a) z) = z := by
  rw [← Z.sections_coeff,cEv_map,eval_C]

theorem cJet_fst (f : Z.R a) : (cJet x a ha hv f).fst = cEv x a ha f := by
  obtain ⟨f,rfl⟩ := Z.sections_surjective a f
  rw [cEv_map,cJet_map]
  rfl

theorem cJet_ratio (j : Idx r) : cJet x a ha hv (Z.ratio a j) =
    pair (x.coord j) (v j) * (pair (x.coord a) (v a))⁻¹ := by
  rw [ratio,cJet_map,jetPoly_normal]

theorem cEv_ratio (j : Idx r) : cEv x a ha (Z.ratio a j) =
    x.coord j / x.coord a := by
  rw [ratio,cEv_map,eval_X]
  exact (mul_comm ..).trans (div_eq_mul_inv _ _).symm

theorem cJet_unit (b : Idx r) (hb : x.coord b ≠ 0) :
    IsUnit (cJet x a ha hv (Z.ratio a b)) := by
  rw [isUnit_iff_isUnit_fst,cJet_fst,cEv_ratio,isUnit_iff_ne_zero]
  exact div_ne_zero hb ha

theorem hom_ext {T : Type} [CommRing T] (f g : Z.R a →+* T)
    (hc : ∀ z, f (coefficientMap Z.proj (Z.U a) z) = g (coefficientMap Z.proj (Z.U a) z))
    (hr : ∀ j, f (Z.ratio a j) = g (Z.ratio a j)) : f = g := by
  have he : f.comp (Z.sectionsMap a) = g.comp (Z.sectionsMap a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,RingHom.comp_apply,Z.sections_coeff,hc]
    exact hr
  exact RingHom.ext fun t => by
    obtain ⟨p,rfl⟩ := Z.sections_surjective a t
    exact DFunLike.congr_fun he p

end NcCubic.Paper.LowTwist.Variety
