/- Lift to the target charts and clear all denominators with a common exponent. -/
module
public import NcCubic.PolarAffineLocus

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
open SchemeAut (over projection chartι chartι_projection onChart chartι_transport)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
open IsLocalRing (maximalIdeal)

variable [IsLocalRing A]

def patches (F G : Equation (n+1) A) (F₀ : Equation (n+1) B) (e : A →+* B)
    (hF : F₀.form = map e F.form) (hG : F₀.form = map e G.form)
    (he : RingHom.ker e = maximalIdeal A) (φ : over F ≅ over G)
    (hφ : change F G F₀ F₀ e hF hG φ = Iso.refl (over F₀)) : Patches φ := by
  choose b hb hr using exists_patch F G F₀ e hF hG he φ hφ
  let t (i : Fin (n+1)) :=
    IsOpenImmersion.lift (chartι G i) (patch F i (b i) ≫ φ.hom.left) (hr i)
  let f (i : Fin (n+1)) := (Spec.preimage (t i)).hom
  have hclear := clear_powers b (fun i a => f i (G.chart i (X a)))
  let r := hclear.choose
  choose w hw using hclear.choose_spec
  refine ⟨b,hb,f,fun i => ?_,r,w,hw⟩
  change Spec.map (Spec.preimage (t i)) ≫ _ = _
  rw [Spec.map_preimage]
  exact (IsOpenImmersion.lift_fac _ _ _).trans (Category.assoc _ _ _)

end NcCubic.Paper.Moving
