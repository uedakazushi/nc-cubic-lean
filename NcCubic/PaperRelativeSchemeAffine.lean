/- The affine test-object equivalences and change of scalars. -/
module
public import NcCubic.PaperRelativeSchemeSections

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory Opposite SchemeOrbit
variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ D] {X : Over Base}

def affineMap (f : A →ₐ[ℂ] B) : affine B ⟶ affine A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom))
    (by
      change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext f.commutes)))

theorem affineMap_comp (f : A →ₐ[ℂ] B) (g : B →ₐ[ℂ] D) :
    affineMap (g.comp f) = affineMap g ≫ affineMap f :=
  Over.OverMorphism.ext (Spec.map_comp (CommRingCat.ofHom f.toRingHom)
    (CommRingCat.ofHom g.toRingHom))

theorem affineMap_id (A : Type) [CommRing A] [Algebra ℂ A] :
    affineMap (AlgHom.id ℂ A) = 𝟙 _ := Over.OverMorphism.ext (Spec.map_id _)

theorem hom_post (f : X ⟶ affine A) (p : B →ₐ[ℂ] A) :
    hom B X (f ≫ affineMap p) = (hom A X f).comp p :=
  AlgHom.ext fun b => DFunLike.congr_fun (post (X := X) f.left p.toRingHom) b

def coord (A : Type) [CommRing A] [Algebra ℂ A] : A ≃ₐ[ℂ] Global (affine A) :=
  AlgEquiv.ofBijective (hom A (affine A) (𝟙 _)) (by
    change Function.Bijective (specRingHomEquiv A _ (𝟙 (Spec (.of A))))
    rw [specRingHomEquiv_id]
    exact (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv.bijective)

theorem coord_apply (a : A) : coord A a = (Scheme.ΓSpecIso (.of A)).inv.hom a :=
  DFunLike.congr_fun (specRingHomEquiv_id A) a

theorem pull_coord (f : A →ₐ[ℂ] B) (a : A) :
    pull (affineMap f) (coord A a) = coord B (f a) := by
  have h := hom_comp (affineMap f) (𝟙 (affine A))
  rw [Category.comp_id] at h
  have h' := hom_post (𝟙 (affine B)) f
  rw [Category.id_comp] at h'
  exact DFunLike.congr_fun (h.symm.trans h') a

end NcCubic.Paper.RelativeScheme
