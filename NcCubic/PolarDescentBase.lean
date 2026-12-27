/- The pullback squares of a smooth cubic equation over any coefficient ring. -/
module
public import NcCubic.PaperAutTransport

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Approximation.Based
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {R : Type} [CommRing R] (F : Equation (n+1) R) {A B C : Type}
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]

abbrev source (A : Type) [CommRing A] [Algebra R A] := F.base (algebraMap R A)

abbrev toBase (R : Type) [CommRing R] (A : Type) [CommRing A] [Algebra R A] := Spec.map (ofHom (algebraMap R A))

abbrev proj (A : Type) [CommRing A] [Algebra R A] := transport F (source F A) (algebraMap R A) rfl

theorem square (A : Type) [CommRing A] [Algebra R A] :
    IsPullback (proj F A) (projection (source F A)) (projection F) (toBase R A) :=
  transportPullback _ _ _ rfl

theorem form_map (e : A →ₐ[R] B) : (source F B).form = map e.toRingHom (source F A).form := by
  change map (algebraMap R B) F.form = map e.toRingHom (map (algebraMap R A) F.form)
  rw [map_map,show e.toRingHom.comp (algebraMap R A) = algebraMap R B from e.comp_algebraMap]

abbrev transition (e : A →ₐ[R] B) := transport (source F A) (source F B) e.toRingHom (form_map F e)
@[reassoc]
theorem transition_proj (e : A →ₐ[R] B) : transition F e ≫ proj F A = proj F B :=
  transport_comp _ _ _ _ _ _ _ _ _ e.comp_algebraMap

theorem transition_comp (e : A →ₐ[R] B) (f : B →ₐ[R] C) :
    transition F f ≫ transition F e = transition F (f.comp e) :=
  transport_comp _ _ _ _ _ _ _ _ _ rfl

end NcCubic.Paper.SchemeAut.Approximation.Based
