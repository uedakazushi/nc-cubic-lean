/- Normalize the isomorphism on a chosen fibre by removing any lift
of the prescribed coordinate change. -/
module
public import NcCubic.PolarMovingBase

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open SchemeAut (over)
open RelativePGL
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {F G : Equation (n+1) A} (φ : over F ≅ over G)

theorem Induces.determines {φ ψ : over F ≅ over G} {g : Change (n+1) A}
    (h : Induces φ g) (k : Induces ψ g) : φ = ψ := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  rfl

theorem normalize (F' G' : Equation (n+1) B) (e : A →+* B)
    (hF : F'.form = map e F.form) (hG : G'.form = map e G.form)
    (g : Change (n+1) A)
    (h : Induces (change F G F' G' e hF hG φ) (Change.base e g)) :
    ∃ (H : Equation (n+1) A) (hH : G'.form = map e H.form) (ψ : over H ≅ over G),
      change H G G' G' e hH hG ψ = Iso.refl _ ∧
      ∀ k : Change (n+1) A, Induces ψ k → Induces φ (k*g) := by
  let H := (F.change g.1).scale g.2
  let κ := LinearChange.overIso F H g rfl
  have hk : Induces κ g := ⟨rfl,rfl⟩
  have hH : G'.form = map e H.form := by
    change G'.form = map e (Change.cubic g F.form)
    rw [← Change.cubic_base,← hF]
    exact h.choose.symm
  have hκ := h.determines (hk.change F' G' e hF hH)
  refine ⟨H,hH,κ.symm ≪≫ φ,?_,?_⟩
  · rw [change_trans H F G' F' e hH hF G G' hG,change_symm,hκ,Iso.symm_self_id]
  · intro k hψ
    have he := hk.trans hψ
    rw [Iso.self_symm_id_assoc] at he
    exact he

end NcCubic.Paper.Moving
