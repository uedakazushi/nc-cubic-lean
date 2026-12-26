/- Complex fibres detect automorphisms over arbitrary finite-type
complex algebras. First separate the action on the reduced scheme by
closed points, then remove the nilpotent thickening by rigidity. -/
module
public import NcCubic.PaperAutConstant
public import NcCubic.PaperAutNilpotent
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut.Constant
open AlgebraicGeometry CategoryTheory Family MvPolynomial
open CommRingCat (ofHom)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (F : Equation (n+1) ℂ) {A : Type}
  [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

theorem reduced_rigidity [_root_.IsReduced A] (hN : 2 ≤ n+1) (φ : aut F A)
    (hφ : ∀ e : A →ₐ[ℂ] ℂ, specialize F e φ = 1) : φ = 1 := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : IsReduced (source F A).hypersurface := reduced F A hN
  have : Smooth (projection F) := LinearAction.smooth F hN
  have : IsSeparated (projection F) := LinearAction.separated F
  have : LocallyOfFiniteType (toComplex A) := structure_finiteType A
  have : Smooth (projection (source F A)) := smooth F A hN
  have h : LocallyOfFiniteType (proj F A ≫ projection F) := by rw [(square F A).w]; infer_instance
  have he : (arrow (source F A) φ ≫ proj F A) ≫ projection F = proj F A ≫ projection F := by
    rw [Category.assoc,(square F A).w,← Category.assoc,arrow_projection]
  apply transport_ext F (source F A) (algebraMap ℂ A) rfl
  rw [arrow_one,Category.id_comp]
  have : LocallyOfFiniteType ((arrow (source F A) φ ≫ proj F A) ≫ projection F) := he.symm ▸ h
  apply ext_of_apply_eq (projection F) Set.univ isClosed_univ.isLocallyClosed dense_univ _ he
  intro x _ hx
  have hy : LocallyOfFiniteType (projection (source F A) ≫ toComplex A) := inferInstance
  let p := pointOfClosedPoint (projection (source F A) ≫ toComplex A) x hx
  obtain ⟨e,he⟩ := point_fibre F p (pointOfClosedPoint_comp _ x hx)
  have hs : fibre F e ≫ arrow (source F A) φ = fibre F e := by
    rw [← change_transport]
    change arrow F (specialize F e φ) ≫ _ = _
    rw [hφ,arrow_one,Category.id_comp]
  have hp : p ≫ arrow (source F A) φ = p := by
    calc
      _ = (p ≫ proj F A ≫ fibre F e) ≫ arrow (source F A) φ := congrArg (· ≫ _) he.symm
      _ = p := by rw [Category.assoc,Category.assoc,hs,he]
  have hpx : p (IsLocalRing.closedPoint ℂ) = x := pointOfClosedPoint_apply _ _ _ _
  rw [Scheme.Hom.comp_apply,← hpx,← Scheme.Hom.comp_apply p (arrow (source F A) φ),hp]

theorem rigidity (hN : 5 ≤ n+1) (φ : aut F A)
    (hφ : ∀ e : A →ₐ[ℂ] ℂ, specialize F e φ = 1) : φ = 1 := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let J := nilradical A
  let e := Ideal.Quotient.mkₐ ℂ J
  have : _root_.IsReduced (A ⧸ J) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have reduce (G : Equation (n+1) (A ⧸ J)) (h : G.form = map e.toRingHom (source F A).form)
      (hs : change (source F A) G e.toRingHom h φ = 1) : φ = 1 := by
    have he : G = (source F A).base e.toRingHom := Equation.ext h
    subst G
    exact reduction (source F A) φ hN hs
  apply reduce (source F (A ⧸ J)) (form_map F e)
  change extend F e φ = 1
  apply reduced_rigidity F (by omega)
  intro f
  rw [specialize_comp,hφ]

theorem ext (hN : 5 ≤ n+1) {φ ψ : aut F A}
    (h : ∀ e : A →ₐ[ℂ] ℂ, specialize F e φ = specialize F e ψ) : φ = ψ := by
  apply div_eq_one.mp
  apply rigidity F hN
  intro e
  rw [map_div,h,div_self']

end NcCubic.Paper.SchemeAut.Constant
