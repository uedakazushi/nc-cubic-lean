/- A first-order point over the overlap is the same in both
normalizations. Pairwise compatibility uses actual restriction to
the intersection of the standard opens. -/
module

public import NcCubic.PaperVanishingChartJet
public import NcCubic.PaperVanishingProbe
public import NcCubic.PaperVanishingTensor

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist.Variety
open AlgebraicGeometry CategoryTheory TrivSqZeroExt
open Geometry.AffineSmoothness (coefficientMap)
variable {r n p : ℕ} {Z : Variety r n}

abbrev Γ₀ {X : Scheme.{0}} (U : X.Opens) := Γ(X,U)
abbrev coeff {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.Opens) :=
  coefficientMap f U

variable (Z) (a b : Idx r)
abbrev overlap := Z.U a ⊓ Z.U b
abbrev left : Z.overlap a b ≤ Z.U a := inf_le_left
abbrev right : Z.overlap a b ≤ Z.U b := inf_le_right

theorem extend_chart {T : Type} [CommRing T] (g : Z.R a →+* T) (hu : IsUnit (g (Z.ratio a b))) :
    ∃! f : Γ₀ (Z.overlap a b) →+* T, ∀ t, f (res (Z.left a b) t) = g t := by
  let := (res (Z.left a b)).toAlgebra
  have : IsLocalization.Away (Z.ratio a b) (Γ₀ (Z.overlap a b)) :=
    (Z.affine a).isLocalization_of_eq_basicOpen _ (homOfLE (Z.left a b)) (Z.basic_ratio a b).symm
  refine ⟨IsLocalization.Away.lift _ hu,IsLocalization.Away.lift_eq _ hu,?_⟩
  intro h hh
  apply IsLocalization.ringHom_ext (Submonoid.powers (Z.ratio a b))
  ext1 t
  exact (hh t).trans (IsLocalization.Away.lift_eq _ hu t).symm

variable {Z} (x : Z.Point) (ha : x.coord a ≠ 0) (hb : x.coord b ≠ 0)

theorem jet_right {v : Vec r} (hv : v ∈ tangent x) (f : Γ₀ (Z.overlap a b) →+* Jet)
    (hf : ∀ t, f (res (Z.left a b) t) = cJet x a ha hv t) (t : Z.R b) :
    f (res (Z.right a b) t) = cJet x b hb hv t := by
  have he : f.comp (res (Z.right a b)) = cJet x b hb hv := by
    apply hom_ext
    · intro z
      rw [RingHom.comp_apply,res_coeff,← res_coeff Z.proj (Z.left a b),hf,
        cJet_coeff,cJet_coeff]
    intro j
    apply (cJet_unit x a ha hv b hb).mul_left_cancel
    rw [RingHom.comp_apply,← hf,← map_mul,Z.ratio_mul,hf,hf]
    rw [cJet_ratio,cJet_ratio,cJet_ratio]
    have hu : (pair (x.coord b) (v b))⁻¹ * pair (x.coord b) (v b) = 1 :=
      TrivSqZeroExt.inv_mul_cancel hb
    rw [show ∀ u v s t : Jet, u * t * (s * v) = s * t * (v * u) by intros; ring,hu,mul_one]
  exact DFunLike.congr_fun he t

def probe (u : Z.Args p) (a : Idx r) (ha : u.x.coord a ≠ 0) :
    Probe (coeff Z.proj (Z.U a)) p where
  ev := cEv u.x a ha
  jet i := cJet u.x a ha (u.mem i)
  coeff := cEv_coeff u.x a ha
  scalars i := cJet_coeff u.x a ha (u.mem i)
  first i := cJet_fst u.x a ha (u.mem i)

end NcCubic.Paper.LowTwist.Variety
