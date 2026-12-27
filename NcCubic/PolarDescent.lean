/- Reduction of projective linearization over every local complex
algebra to the noetherian case with complex residue. -/
module
public import NcCubic.PolarDescentFinite
public import NcCubic.PolarDescentLocal

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open Family CategoryTheory MvPolynomial
open SchemeAut (over)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem local_of_noetherian {n : ℕ}
    (h : ∀ {B : Type} [CommRing B] [Algebra ℂ B] [IsLocalRing B] [IsNoetherianRing B]
      (e : B →+* ℂ), Function.Surjective e → ∀ (F G : Equation (n+1) B)
      (φ : over F ≅ over G), IsLinear φ)
    {A : Type} [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    (F G : Equation (n+1) A) (φ : over F ≅ over G) : IsLinear φ := by
  obtain ⟨S,_,_,hs,f,F₀,G₀,ψ,hF,hG,hφ⟩ := finite_model F G φ
  obtain ⟨B,_,_,_,_,e,he,u,v,hv⟩ := local_factor f
  have hu (P : Equation (n+1) S) :
      map v (P.base u).form = map f P.form := by
    change map v (map u P.form) = _
    rw [map_map,hv]
  have hF' := hF.trans (hu F₀).symm
  have hG' := hG.trans (hu G₀).symm
  have hh := h e he (F₀.base u) (G₀.base u)
    (change F₀ G₀ (F₀.base u) (G₀.base u) u rfl rfl ψ)
  have hi := hh.change F G v hF' hG'
  rw [change_comp _ _ _ _ _ _ _ _ _ _ _ _ f hF hG hv,hφ] at hi
  exact hi

end NcCubic.Paper.Moving
