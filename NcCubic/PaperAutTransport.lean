/- Base-change functoriality for actual automorphisms over the
coefficient scheme. -/
module
public import NcCubic.PaperAutBase
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
  (F : Equation (n+1) A) (G : Equation (n+1) B) (e : A →+* B) (h : G.form = map e F.form)

instance transport_affine : IsAffineHom (transport F G e h) :=
  MorphismProperty.of_isPullback (transportPullback F G e h).flip inferInstance

abbrev arrow (φ : Aut (over F)) : F.hypersurface ⟶ F.hypersurface :=
  φ.asIso.hom.left

theorem arrow_injective : Function.Injective (arrow F) := by
  intro φ ψ hp
  apply Aut.ext
  apply Iso.ext
  exact Over.OverMorphism.ext hp

@[reassoc]
theorem arrow_projection (φ : Aut (over F)) :
    arrow F φ ≫ projection F = projection F := Over.w _

theorem arrow_one : arrow F 1 = 𝟙 _ := rfl

theorem arrow_mul (φ ψ : Aut (over F)) :
    arrow F (φ*ψ) = arrow F ψ ≫ arrow F φ := rfl

theorem arrow_cancel (φ : Aut (over F)) :
    arrow F φ ≫ arrow F φ⁻¹ = 𝟙 _ := by rw [← arrow_mul,inv_mul_cancel,arrow_one]

def pullEnd (φ : F.hypersurface ⟶ F.hypersurface) (hφ : φ ≫ projection F = projection F) :
    G.hypersurface ⟶ G.hypersurface :=
  (transportPullback F G e h).lift (transport F G e h ≫ φ) (projection G)
    (by rw [Category.assoc,hφ,transport_projection])

@[reassoc]
theorem pullEnd_transport (φ : F.hypersurface ⟶ F.hypersurface)
    (hφ : φ ≫ projection F = projection F) :
    pullEnd F G e h φ hφ ≫ transport F G e h = transport F G e h ≫ φ :=
  (transportPullback F G e h).lift_fst _ _ _

@[reassoc]
theorem pullEnd_projection (φ : F.hypersurface ⟶ F.hypersurface)
    (hφ : φ ≫ projection F = projection F) :
    pullEnd F G e h φ hφ ≫ projection G = projection G :=
  (transportPullback F G e h).lift_snd _ _ _

theorem pullEnd_cancel (φ ψ : F.hypersurface ⟶ F.hypersurface)
    (hφ : φ ≫ projection F = projection F) (hψ : ψ ≫ projection F = projection F)
    (he : φ ≫ ψ = 𝟙 _) :
    pullEnd F G e h φ hφ ≫ pullEnd F G e h ψ hψ = 𝟙 _ := by
  apply (transportPullback F G e h).hom_ext
  · rw [Category.assoc,pullEnd_transport,pullEnd_transport_assoc,he,Category.comp_id,Category.id_comp]
  · rw [Category.assoc,pullEnd_projection,pullEnd_projection,Category.id_comp]

def changeAut (φ : Aut (over F)) : Aut (over G) :=
  Aut.of (Over.isoMk
    (show G.hypersurface ≅ G.hypersurface from
      ⟨pullEnd F G e h _ (arrow_projection F φ),pullEnd F G e h _ (arrow_projection F φ⁻¹),
        pullEnd_cancel F G e h _ _ _ _ (arrow_cancel F φ),
        pullEnd_cancel F G e h _ _ _ _ (by rw [← arrow_mul,mul_inv_cancel,arrow_one])⟩)
    (pullEnd_projection F G e h _ (arrow_projection F φ)))

@[reassoc]
theorem changeAut_transport (φ : Aut (over F)) :
    arrow G (changeAut F G e h φ) ≫ transport F G e h = transport F G e h ≫ arrow F φ :=
  pullEnd_transport F G e h _ (arrow_projection F φ)

theorem transport_ext {φ ψ : Aut (over G)}
    (he : arrow G φ ≫ transport F G e h = arrow G ψ ≫ transport F G e h) : φ = ψ :=
  arrow_injective G ((transportPullback F G e h).hom_ext he
    ((arrow_projection _ _).trans (arrow_projection _ _).symm))

def change : Aut (over F) →* Aut (over G) where
  toFun := changeAut F G e h
  map_one' := by
    apply transport_ext F G e h
    rw [changeAut_transport,arrow_one,arrow_one,Category.id_comp,Category.comp_id]
  map_mul' φ ψ := by
    apply transport_ext F G e h
    rw [changeAut_transport,arrow_mul,arrow_mul,Category.assoc,changeAut_transport,changeAut_transport_assoc]

@[reassoc]
theorem change_transport (φ : Aut (over F)) :
    arrow G (change F G e h φ) ≫ transport F G e h = transport F G e h ≫ arrow F φ :=
  changeAut_transport F G e h φ

theorem change_id (e : A →+* A) (he : e = RingHom.id A) (h : F.form = map e F.form)
    (φ : Aut (over F)) : change F F e h φ = φ := by
  apply transport_ext F F e h
  rw [change_transport,transport_id _ e he,Category.comp_id,Category.id_comp]

theorem change_comp (H : Equation (n+1) D) (f : B →+* D) (hf : H.form = map f G.form)
    (g : A →+* D) (hg : H.form = map g F.form) (he : f.comp e = g)
    (φ : Aut (over F)) :
    change G H f hf (change F G e h φ) = change F H g hg φ := by
  apply transport_ext F H g hg
  rw [change_transport F H,← transport_comp F G e h H f hf g hg he,
    change_transport_assoc,change_transport,Category.assoc]

end NcCubic.Paper.SchemeAut
