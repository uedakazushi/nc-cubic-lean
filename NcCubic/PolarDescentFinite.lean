/- Algebraic approximation of the full two-equation isomorphism.
There is a single finite-type complex algebra carrying a model of
the equations, their smoothness certificates and the isomorphism. -/
module
public import NcCubic.PolarDescentIso
public import NcCubic.PolarDescentEquation
public import NcCubic.PolarAffineCover

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open Family AlgebraicGeometry CategoryTheory
open SchemeAut (projection over)
open SchemeAut.Approximation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {n : ℕ} {A : Type} [CommRing A]

theorem finite_presentation [IsNoetherianRing A] (F : Equation (n+1) A) :
    LocallyOfFinitePresentation (projection F) := by
  have : IsProper (projection F) := proper_projection F
  exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance

variable [Algebra ℂ A]

theorem finite_model (F G : Equation (n+1) A) (φ : over F ≅ over G) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B), Algebra.FiniteType ℂ B ∧
      ∃ (e : B →+* A) (F₁ G₁ : Equation (n+1) B) (ψ : over F₁ ≅ over G₁)
        (hF : F.form = MvPolynomial.map e F₁.form) (hG : G.form = MvPolynomial.map e G₁.form),
          change F₁ G₁ F G e hF hG ψ = φ := by
  obtain ⟨S,hS,F₀,G₀,rfl,rfl⟩ := equations_over F G
  have hs : Algebra.FiniteType ℂ S := S.fg_iff_finiteType.mp hS
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℂ S
  have : LocallyOfFinitePresentation (projection F₀) := finite_presentation F₀
  have : LocallyOfFinitePresentation (projection G₀) := finite_presentation G₀
  obtain ⟨i,ψ,hψ⟩ := descent_iso F₀ G₀ (A := A) φ
  have ht : Algebra.FiniteType S (ring i) :=
    i.unop.val.fg_iff_finiteType.mp i.unop.property
  have hfin : Algebra.FiniteType ℂ (ring i) := Algebra.FiniteType.trans hs ht
  exact ⟨ring i,inferInstance,inferInstance,hfin,(incl i).toRingHom,stage F₀ i,stage G₀ i,ψ,
    Based.form_map F₀ (incl i),Based.form_map G₀ (incl i),hψ⟩

end NcCubic.Paper.Moving
