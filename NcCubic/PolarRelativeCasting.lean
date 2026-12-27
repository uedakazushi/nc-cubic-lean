/- Transport at the endpoints of a pointwise arrow does not change
the section of the arrow presheaf or the underlying map of schemes. -/
module
public import NcCubic.PolarRelativeStrict
public import NcCubic.PolarRelativePoints
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Stack
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {C : BigFppfSite.{0}} {S : Scheme.{0}} {hS : C.Contains S}
    {B : AlgebraicSpaces C S hS} {W X Y Z : GroupoidInAlgebraicSpaces C S hS B}
variable {T U : BigFppfOver C S hS}

theorem mk_inj (x y : X.objects.obj.obj (op T)) (e : mk X T x = mk X T y) : x = y := by
  have h := congrArg (quotientPrestackEquivalence X).inverse.obj e
  exact Pseudofunctor.CoGrothendieck.ext_iff.mp h |>.2 |> eq_of_heq

theorem transport {x x' : X.objects.obj.obj (op T)} {y y' : X.objects.obj.obj (op U)}
    (a : mk X T x ⟶ mk X U y) (b : mk X T x' ⟶ mk X U y') (h : x = x') (k : y = y') :
    a ≫ eqToHom (congrArg (mk X U) k) = eqToHom (congrArg (mk X T) h) ≫ b ↔
      underlying a = underlying b ∧ arrow a = arrow b := by
  subst x' y'
  rw [eqToHom_refl,eqToHom_refl,Category.comp_id,Category.id_comp]
  exact ⟨fun e => ⟨congrArg underlying e,congrArg arrow e⟩,
    fun e => morphism_ext e.1 e.2⟩

theorem cast {x : Pt X} {y y' : X.objects.obj.obj (op U)}
    (a : x ⟶ mk X U y) (b : x ⟶ mk X U y') (k : y = y') :
    a ≫ eqToHom (congrArg (mk X U) k) = b ↔
      underlying a = underlying b ∧ arrow a = arrow b := by
  subst y'
  rw [eqToHom_refl,Category.comp_id]
  exact ⟨fun e => ⟨congrArg underlying e,congrArg arrow e⟩,
    fun e => morphism_ext e.1 e.2⟩

theorem app_pullback {A B D E : (BigFppfOver C S hS)ᵒᵖ ⥤ Type}
    {f : A ⟶ B} {p : A ⟶ D} {q : B ⟶ E} {g : D ⟶ E}
    (h : IsPullback f p q g) (T : (BigFppfOver C S hS)ᵒᵖ) :
    IsPullback (f.app T) (p.app T) (q.app T) (g.app T) :=
  h.map ((evaluation _ _).obj T)

end NcCubic.Paper.RelativeFibre.Descent
