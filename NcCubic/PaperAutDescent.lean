/- The fixed-cubic automorphism case of the two-family descent theorem. -/
module
public import NcCubic.PolarDescentIso
public import NcCubic.PaperAutConstant

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Approximation
open AlgebraicGeometry CategoryTheory Family Constant
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (F : Equation (n+1) ℂ) {A : Type} [CommRing A] [Algebra ℂ A]

theorem descent (hN : 2 ≤ n+1) (φ : aut F A) :
    ∃ (k : I ℂ A) (ψ : aut F (ring k)), extend F (incl k) ψ = φ := by
  have : Smooth (projection F) := LinearAction.smooth F hN
  obtain ⟨k,ψ,hψ⟩ := descent_iso F F (A := A) φ.asIso
  refine ⟨k,Aut.of ψ,transport_ext (stage F k) (source F A) (incl k).toRingHom
    (form_map F (incl k)) ?_⟩
  rw [extend,change_transport]
  have he := Moving.change_transport (stage F k) (stage F k)
    (Based.source F A) (Based.source F A) (incl k).toRingHom
    (Based.form_map F (incl k)) (Based.form_map F (incl k)) ψ
  rw [hψ] at he
  exact he.symm

end NcCubic.Paper.SchemeAut.Approximation
