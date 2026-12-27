/- Reduction of local linearization over a complex point to the
case of a special fibre isomorphism equal to the identity. -/
module
public import NcCubic.PolarMovingNormalize
public import NcCubic.PaperRelativeIso
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open SchemeAut (over)
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

section
variable {N n : ℕ} {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A]

theorem lift_local [Nontrivial B] (e : A →+* B) (he : Function.Surjective e)
    (g : Change N B) : ∃ k : Change N A, Change.base e k = g := by
  have hloc := IsLocalHom.of_surjective e he
  choose M hM using fun i j => he (g.1.val i j)
  let K := Matrix.of M
  have hK : K.map e = g.1.val := Matrix.ext hM
  have h : IsUnit K := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_of_map_unit e
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hK]
    exact (Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit
  obtain ⟨a,ha⟩ := he g.2.val
  have u := isUnit_of_map_unit e a (ha.symm ▸ g.2.isUnit)
  exact ⟨(h.unit,u.unit),Prod.ext (Units.ext hK) (Units.ext ha)⟩

/-- A single lift of the matrix on the closed fibre suffices for
normalization. No compatibility of the original map to ℂ with a
chosen algebra structure is required. -/
theorem of_normalized_at (hN : 5 ≤ n+1) (e : A →+* ℂ) (he : Function.Surjective e)
    (h : ∀ (F G : Equation (n+1) A) (φ : over F ≅ over G) (H : Equation (n+1) ℂ)
      (hF : H.form = map e F.form) (hG : H.form = map e G.form),
      change F G H H e hF hG φ = Iso.refl _ → IsLinear φ)
    (F G : Equation (n+1) A) (φ : over F ≅ over G) : IsLinear φ := by
  have ho : IsLinear (change F G (F.base e) (G.base e) e rfl rfl φ) :=
    RelativeIso.exists_change hN _
  obtain ⟨g,hg⟩ := ho
  obtain ⟨k,rfl⟩ := lift_local e he g
  obtain ⟨H,hH,ψ,hψ,hk⟩ := normalize φ _ _ e rfl rfl k hg
  obtain ⟨l,hl⟩ := h H G ψ (G.base e) hH rfl hψ
  exact ⟨l*k,hk l hl⟩

end

theorem of_normalized
    (h : ∀ {n : ℕ}, 5 ≤ n+1 → ∀ {A : Type} [CommRing A] [Algebra ℂ A]
      [IsLocalRing A] [IsNoetherianRing A] (e : A →+* ℂ), Function.Surjective e →
      ∀ (F G : Equation (n+1) A) (φ : over F ≅ over G) (H : Equation (n+1) ℂ)
        (hF : H.form = map e F.form) (hG : H.form = map e G.form),
        change F G H H e hF hG φ = Iso.refl _ → IsLinear φ) :
    ∀ {n : ℕ}, 5 ≤ n+1 → ∀ {A : Type} [CommRing A] [Algebra ℂ A]
      [IsLocalRing A] [IsNoetherianRing A] (e : A →+* ℂ), Function.Surjective e →
      ∀ (F G : Equation (n+1) A) (φ : over F ≅ over G), IsLinear φ := by
  intro n hN A _ _ _ _ e he
  exact of_normalized_at hN e he (h hN e he)

end NcCubic.Paper.Moving
