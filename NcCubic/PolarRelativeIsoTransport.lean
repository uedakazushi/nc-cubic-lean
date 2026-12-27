/- An equivalence over the base preserves the automorphism sheaf,
also for a change of the universe of the morphisms of the fibres. -/
module
public import NcCubic.PolarRelativeIsoSections
public import StacksFrontier.CategoryTheory.Sites.Stackification.UniversalPropertyExistence
public import StacksFrontier.CategoryTheory.Sites.Stackification.RawLocalEquality

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor Opposite
set_option maxHeartbeats 185000
set_option backward.isDefEq.respectTransparency false

variable {B E F : Type 1} [Category.{0} B] [Category.{1} E] [Category.{0} F]
    {p : E ⥤ B} {q : F ⥤ B} [p.IsFibered] [q.IsFibered]
    {K : E ⥤ F} (h : IsFibredOneMorphism p q K)
    (hf : K.Full) (hg : K.Faithful) {T : B} (x : p.Fiber T) (V : Over T)

abbrev transported := (fiberFunctorOfCompEq h.comp_eq T).obj x

def onAut : CategoryTheory.Aut (pullbackFiber p x V.hom) ≃*
    CategoryTheory.Aut (pullbackFiber q (transported h x) V.hom) :=
  ((Classical.choice (fullyFaithful_fiberFunctorOfCompEq h.comp_eq hf hg V.left)).autMulEquivOfFullyFaithful (pullbackFiber p x V.hom)).trans
      (CategoryTheory.Aut.autMulEquivOfIso (h.mapPullbackFiberIso x V.hom).symm)

theorem onAut_hom (z : CategoryTheory.Aut (pullbackFiber p x V.hom)) :
    (onAut h hf hg x V z).asIso.hom = h.morMapAt x x V.hom z.asIso.hom := rfl

def onAutSections : (p.isomPresheaf x x).obj (op V) ≃
    ULift.{1} ((q.isomPresheaf (transported h x) (transported h x)).obj (op V)) :=
  (isoSections p x V).trans ((onAut h hf hg x V).toEquiv.trans
    ((isoSections q (transported h x) V).symm.trans Equiv.ulift.symm))

def onAutIso : p.isomPresheaf x x ≅
    q.isomPresheaf (transported h x) (transported h x) ⋙ uliftFunctor.{1,0} := by
  refine NatIso.ofComponents (fun V => (onAutSections h hf hg x V.unop).toIso) ?_
  intro V W f
  ext z
  apply ULift.ext
  apply Subtype.ext
  exact (h.morRestrict_morMapAt x x f.unop z.val).symm

end NcCubic.Paper.RelativeFibre.Descent
