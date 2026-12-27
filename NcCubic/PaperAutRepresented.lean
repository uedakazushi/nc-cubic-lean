/- The contravariant group-valued automorphism functor, and the
finite étale scheme representing it. -/
module
public import NcCubic.PaperAutGlobal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

@[expose] public noncomputable section
namespace NcCubic.Paper.SchemeAut
open AlgebraicGeometry CategoryTheory Family Opposite
open SchemeOrbit (Base)
open ProjectiveAut (group)
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Model
variable {X S T : Over Base} (P : Model X T)

def restrictHom (Q : Model X S) (f : S ⟶ T) : P.group →* Q.group where
  toFun := P.restrict Q f
  map_one' := by
    apply Q.ext
    intros
    rw [atPoint_restrict,atPoint_one,atPoint_one]
  map_mul' φ ψ := by
    apply Q.ext
    intros
    rw [atPoint_restrict,atPoint_mul,atPoint_mul,atPoint_restrict,atPoint_restrict]

theorem restrict_id (φ : P.group) : P.restrict P (𝟙 _) φ = φ := by
  apply P.ext
  intros
  rw [atPoint_restrict,Category.comp_id]

end Model

variable {n : ℕ} (F : Equation (n+1) ℂ) (hN : 5 ≤ n+1)

/-- The value at a scheme is the automorphism group of the pullback
of the cubic to it, in the slice category over that scheme. -/
def relativeAutFunctor : (Over Base)ᵒᵖ ⥤ GrpCat where
  obj T := GrpCat.of (Aut (Over.mk (Limits.pullback.snd (projection F) T.unop.hom)))
  map f := GrpCat.ofHom ((baseProduct F _).restrictHom (baseProduct F _) f.unop)
  map_id T := GrpCat.hom_ext (MonoidHom.ext ((baseProduct F T.unop).restrict_id))
  map_comp {U V W} f g := GrpCat.hom_ext (MonoidHom.ext fun φ =>
    ((baseProduct F U.unop).restrict_comp (baseProduct F V.unop) f.unop
      (baseProduct F W.unop) g.unop φ).symm)

def represented :
    (relativeAutFunctor F ⋙ forget GrpCat).RepresentableBy (SchemeOrbit.Constant (group F)) where
  homEquiv {T} := (allAutomorphisms F hN T).toEquiv
  homEquiv_comp f p := (allAutomorphisms_natural F hN f p).symm

/-- The group law used here is the given law on the constant group
scheme, before invoking representability. -/
def groupRepresentation :
    yonedaGrp.obj (constantGroupScheme (group F) Base) ≅ relativeAutFunctor F :=
  NatIso.ofComponents (fun T => MulEquiv.toGrpIso (allAutomorphisms F hN T.unop))
    fun e => GrpCat.hom_ext (MonoidHom.ext fun p => (allAutomorphisms_natural F hN e.unop p).symm)

include hN in
theorem finite_etale :
    IsFinite (SchemeOrbit.Constant (group F)).hom ∧ Etale (SchemeOrbit.Constant (group F)).hom ∧
      Nonempty (yonedaGrp.obj (constantGroupScheme (group F) Base) ≅ relativeAutFunctor F) := by
  have := ProjectiveAut.finite_group F (Nat.succ_pos n)
  exact ⟨SchemeOrbit.finite _,SchemeOrbit.etale _,⟨groupRepresentation F hN⟩⟩

theorem unique_global_pushforward {T : Over Base} (φ : (baseProduct F T).group)
    (x : T ⟶ ProjectiveAut.Poisson F) :
    ∃! y, PushesOver F hN φ x y := by
  obtain ⟨p,rfl⟩ := (allAutomorphisms F hN T).surjective φ
  exact ⟨pushed F p x,(allAutomorphisms_push_iff F hN p x _).mp rfl,
    fun y hy => ((allAutomorphisms_push_iff F hN p x y).mpr hy).symm⟩

end NcCubic.Paper.SchemeAut
