/- The smooth open and its inverse image in the affine Jacobi scheme.
The projection remains affine and of finite presentation. -/
module
public import NcCubic.PaperRelativeSchemeFull
public import NcCubic.PaperRelativeSchemeRestrict

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory SchemeOrbit Family RelativeGroup
variable {N : ℕ} {X T : Over Base}

abbrev openObject {X : Over Base} (U : X.left.Opens) : Over Base := Over.mk (U.ι ≫ X.hom)

def inc {X : Over Base} (U : X.left.Opens) : openObject (X := X) U ⟶ X :=
  Over.homMk U.ι rfl

instance (U : X.left.Opens) : Mono (inc (X := X) U) := by
  have : Mono (inc (X := X) U).left := inferInstanceAs (Mono U.ι)
  exact Over.mono_of_mono_left _

theorem through_iff (U : X.left.Opens) (x : T ⟶ X) :
    (∃ y, y ≫ inc U = x) ↔ Set.range x.left ⊆ U := by
  rw [← U.range_ι]
  constructor
  · rintro ⟨y,rfl⟩
    exact fun _ ⟨t,ht⟩ => ⟨y.left t,ht⟩
  · intro h
    let f := IsOpenImmersion.lift U.ι x.left h
    have he : f ≫ U.ι = x.left := IsOpenImmersion.lift_fac _ _ _
    exact ⟨Over.homMk f (by
      change f ≫ U.ι ≫ X.hom = _
      rw [← Category.assoc,he,Over.w]),Over.OverMorphism.ext he⟩

variable (hN : 0 < N)
def smoothOpen (hN : 0 < N) : (CoeffSpace N).left.Opens :=
  ⟨smoothLocus (genericForm N),general_open hN⟩

abbrev pairOpen (hN : 0 < N) : (PairSpace N).left.Opens :=
  (forgetPair N).left ⁻¹ᵁ smoothOpen hN

abbrev BaseSpace (hN : 0 < N) := openObject (X := CoeffSpace N) (smoothOpen hN)
abbrev Total (hN : 0 < N) := openObject (X := PairSpace N) (pairOpen hN)

abbrev baseInc (hN : 0 < N) : BaseSpace hN ⟶ CoeffSpace N := inc (smoothOpen hN)
abbrev totalInc (hN : 0 < N) : Total hN ⟶ PairSpace N := inc (pairOpen hN)

def projection (hN : 0 < N) : Total hN ⟶ BaseSpace hN :=
  Over.homMk ((forgetPair N).left ∣_ smoothOpen hN) (by
    change _ ≫ (smoothOpen hN).ι ≫ (CoeffSpace N).hom =
      (pairOpen hN).ι ≫ (PairSpace N).hom
    rw [← Category.assoc,morphismRestrict_ι,Category.assoc,Over.w])

theorem projection_inc : projection hN ≫ baseInc hN = totalInc hN ≫ forgetPair N :=
  Over.OverMorphism.ext (morphismRestrict_ι _ _)

theorem projection_affine : IsAffineHom (projection hN).left :=
  let := forget_affine N
  Family.restrict_of_affine (forgetPair N).left (smoothOpen hN)

theorem projection_finite : LocallyOfFinitePresentation (projection hN).left := by
  have := forget_finite N
  change LocallyOfFinitePresentation ((forgetPair N).left ∣_ smoothOpen hN)
  infer_instance

end NcCubic.Paper.RelativeScheme
