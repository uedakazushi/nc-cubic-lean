/- Pullback of an isomorphism between two smooth cubic hypersurfaces.
The two equations need not agree, even before changing the base. -/
module
public import NcCubic.PaperAutTransport
public import NcCubic.PaperRelativePGLChangeNatural

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open SchemeAut (over projection transport transportPullback transport_projection
  transport_comp transport_id)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
  (F G : Equation (n+1) A) (F' G' : Equation (n+1) B) (e : A →+* B)
  (hF : F'.form = map e F.form) (hG : G'.form = map e G.form)

def pull (a : F.hypersurface ⟶ G.hypersurface) (ha : a ≫ projection G = projection F) :
    F'.hypersurface ⟶ G'.hypersurface :=
  (transportPullback G G' e hG).lift (transport F F' e hF ≫ a) (projection F')
    (by rw [Category.assoc,ha,transport_projection])

@[reassoc]
theorem pull_transport (a : F.hypersurface ⟶ G.hypersurface) (ha : a ≫ projection G = projection F) :
    pull F G F' G' e hF hG a ha ≫ transport G G' e hG = transport F F' e hF ≫ a :=
  (transportPullback G G' e hG).lift_fst _ _ _

@[reassoc]
theorem pull_projection (a : F.hypersurface ⟶ G.hypersurface) (ha : a ≫ projection G = projection F) :
    pull F G F' G' e hF hG a ha ≫ projection G' = projection F' :=
  (transportPullback G G' e hG).lift_snd _ _ _

theorem pull_cancel (a : F.hypersurface ⟶ G.hypersurface) (b : G.hypersurface ⟶ F.hypersurface)
    (ha : a ≫ projection G = projection F) (hb : b ≫ projection F = projection G)
    (he : a ≫ b = 𝟙 _) :
    pull F G F' G' e hF hG a ha ≫ pull G F G' F' e hG hF b hb = 𝟙 _ := by
  apply (transportPullback F F' e hF).hom_ext
  · rw [Category.assoc,pull_transport,pull_transport_assoc,he,Category.comp_id,Category.id_comp]
  · rw [Category.assoc,pull_projection,pull_projection,Category.id_comp]

def change (φ : over F ≅ over G) : over F' ≅ over G' :=
  Over.isoMk
    (show F'.hypersurface ≅ G'.hypersurface from
      ⟨pull F G F' G' e hF hG φ.hom.left (Over.w φ.hom),
        pull G F G' F' e hG hF φ.inv.left (Over.w φ.inv),
        pull_cancel F G F' G' e hF hG _ _ _ _ (by rw [← Over.comp_left,φ.hom_inv_id]; rfl),
        pull_cancel G F G' F' e hG hF _ _ _ _ (by rw [← Over.comp_left,φ.inv_hom_id]; rfl)⟩)
    (pull_projection F G F' G' e hF hG φ.hom.left (Over.w φ.hom))

theorem change_left (φ : over F ≅ over G) :
    (change F G F' G' e hF hG φ).hom.left =
      pull F G F' G' e hF hG φ.hom.left (Over.w φ.hom) := rfl

@[reassoc]
theorem change_transport (φ : over F ≅ over G) :
    (change F G F' G' e hF hG φ).hom.left ≫ transport G G' e hG =
      transport F F' e hF ≫ φ.hom.left :=
  pull_transport F G F' G' e hF hG _ (Over.w φ.hom)

theorem iso_ext {F G : Equation (n+1) A} {φ ψ : over F ≅ over G}
    (he : φ.hom.left = ψ.hom.left) : φ = ψ :=
  Iso.ext (Over.OverMorphism.ext he)

theorem transport_ext {F' : Equation (n+1) B} {φ ψ : over F' ≅ over G'}
    (he : φ.hom.left ≫ transport G G' e hG = ψ.hom.left ≫ transport G G' e hG) : φ = ψ :=
  iso_ext ((transportPullback G G' e hG).hom_ext he ((Over.w φ.hom).trans (Over.w ψ.hom).symm))

theorem change_eq (φ : over F ≅ over G) (ψ : over F' ≅ over G')
    (he : ψ.hom.left ≫ transport G G' e hG = transport F F' e hF ≫ φ.hom.left) :
    change F G F' G' e hF hG φ = ψ :=
  transport_ext G G' e hG ((change_transport F G F' G' e hF hG φ).trans he.symm)

theorem change_id (e : A →+* A) (he : e = RingHom.id A)
    (hF : F.form = map e F.form) (hG : G.form = map e G.form)
    (φ : over F ≅ over G) : change F G F G e hF hG φ = φ := by
  apply change_eq
  rw [transport_id _ e he,transport_id _ e he]
  exact (Category.comp_id φ.hom.left).trans (Category.id_comp φ.hom.left).symm

theorem change_comp (F'' G'' : Equation (n+1) D) (f : B →+* D)
    (hfF : F''.form = map f F'.form) (hfG : G''.form = map f G'.form)
    (g : A →+* D) (hgF : F''.form = map g F.form) (hgG : G''.form = map g G.form)
    (he : f.comp e = g) (φ : over F ≅ over G) :
    change F' G' F'' G'' f hfF hfG (change F G F' G' e hF hG φ) =
      change F G F'' G'' g hgF hgG φ := by
  symm
  apply change_eq
  rw [← transport_comp G G' e hG G'' f hfG g hgG he,
    ← transport_comp F F' e hF F'' f hfF g hgF he,
    change_transport_assoc,change_transport,Category.assoc]

theorem change_trans (H : Equation (n+1) A) (H' : Equation (n+1) B)
    (hH : H'.form = map e H.form) (φ : over F ≅ over G) (ψ : over G ≅ over H) :
    change F H F' H' e hF hH (φ ≪≫ ψ) =
      change F G F' G' e hF hG φ ≪≫ change G H G' H' e hG hH ψ := by
  apply change_eq
  rw [Iso.trans_hom,Over.comp_left,Iso.trans_hom,Over.comp_left,Category.assoc,
    change_transport,change_transport_assoc]

theorem change_symm (φ : over F ≅ over G) :
    change G F G' F' e hG hF φ.symm = (change F G F' G' e hF hG φ).symm := by
  apply iso_ext
  rfl

variable {F G}

def Induces (φ : over F ≅ over G) (g : Change (n+1) A) : Prop :=
  ∃ hg : Change.cubic g F.form = G.form, RelativePGL.LinearChange.overIso F G g hg = φ

def IsLinear (φ : over F ≅ over G) : Prop :=
  ∃ g : Change (n+1) A, Induces φ g

variable {φ : over F ≅ over G} {g : Change (n+1) A}

theorem Induces.change (h : Induces φ g) (F' G' : Equation (n+1) B) (e : A →+* B)
    (hF : F'.form = map e F.form) (hG : G'.form = map e G.form) :
    Induces (Moving.change F G F' G' e hF hG φ) (Change.base e g) := by
  obtain ⟨hg,rfl⟩ := h
  have h1 : F' = F.base e := Equation.ext hF
  have h2 : G' = G.base e := Equation.ext hG
  subst F' G'
  refine ⟨RelativePGL.LinearChange.base F G g hg e,?_⟩
  symm
  apply change_eq
  exact RelativePGL.LinearChange.natural F G g hg e

theorem IsLinear.change (h : IsLinear φ) (F' G' : Equation (n+1) B) (e : A →+* B)
    (hF : F'.form = map e F.form) (hG : G'.form = map e G.form) :
    IsLinear (Moving.change F G F' G' e hF hG φ) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨_,hg.change F' G' e hF hG⟩

theorem Induces.trans {H : Equation (n+1) A} {ψ : over G ≅ over H} {k : Change (n+1) A}
    (h : Induces φ g) (hk : Induces ψ k) : Induces (φ ≪≫ ψ) (k*g) := by
  obtain ⟨hg,rfl⟩ := h
  obtain ⟨hk',rfl⟩ := hk
  have hkg : Change.cubic (k*g) F.form = H.form := by rw [Change.cubic_mul,hg,hk']
  exact ⟨hkg,iso_ext (RelativePGL.LinearChange.map_mul F G H g hg k hk' hkg)⟩

theorem Induces.symm (h : Induces φ g) : Induces φ.symm g⁻¹ := by
  obtain ⟨hg,rfl⟩ := h
  exact ⟨RelativePGL.LinearChange.inverse F G g hg,iso_ext rfl⟩

theorem Induces.refl (F : Equation (n+1) A) : Induces (Iso.refl (over F)) 1 :=
  ⟨Change.cubic_one _,iso_ext (RelativePGL.LinearChange.map_one F (Change.cubic_one _))⟩

theorem Induces.eq_of_one {φ : over F ≅ over F} (h : Induces φ 1) :
    φ = Iso.refl (over F) := by
  obtain ⟨hg,rfl⟩ := h
  exact iso_ext (RelativePGL.LinearChange.map_one F hg)

end NcCubic.Paper.Moving
