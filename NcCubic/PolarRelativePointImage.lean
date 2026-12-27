/- The canonical map of automorphism sheaves is a homomorphism
on sections, calculated with the pullback comparisons. -/
module
public import NcCubic.PolarRelativeIsoTransport

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre.Descent
open CategoryTheory CategoryTheory.Functor Opposite
set_option maxHeartbeats 145000
set_option backward.isDefEq.respectTransparency false

variable {B E D : Type 1} [Category.{0} B] [Category.{0} E] [Category.{0} D]
    {p : E ⥤ B} {q : D ⥤ B} [p.IsFibered] [q.IsFibered]
    {F : E ⥤ D} (h : IsFibredOneMorphism p q F) {T : B} (x : p.Fiber T)
    (V : Over T)

def onAutomorphisms :
    CategoryTheory.Aut (pullbackFiber p x V.hom) →*
      CategoryTheory.Aut (pullbackFiber q ((fiberFunctorOfCompEq h.comp_eq T).obj x) V.hom) :=
  (CategoryTheory.Aut.autMulEquivOfIso (h.mapPullbackFiberIso x V.hom).symm).toMonoidHom.comp
    ((fiberFunctorOfCompEq h.comp_eq V.left).mapAut (pullbackFiber p x V.hom))

theorem onAutomorphisms_hom (u : CategoryTheory.Aut (pullbackFiber p x V.hom)) :
    (onAutomorphisms h x V u).asIso.hom = h.morMapAt x x V.hom u.asIso.hom := rfl

theorem image_by_equiv {α β γ : Type} (e : α ≃ β) (g : β → γ) (u : α → γ)
    (h : ∀ z, g (e z) = u z) (w : γ) :
    (∃! v, g v = w) ↔ ∃! z, u z = w := by
  constructor
  · rintro ⟨v,hv,huniq⟩
    refine ⟨e.symm v,?_,fun z hz => e.injective ?_⟩
    · change u (e.symm v) = w
      rw [← h,e.apply_symm_apply,hv]
    rw [e.apply_symm_apply]
    exact huniq _ ((h z).trans hz)
  rintro ⟨z,hz,huniq⟩
  refine ⟨e z,(h z).trans hz,?_⟩
  intro v hv
  obtain ⟨t,rfl⟩ := e.surjective v
  exact congrArg e (huniq t ((h t).symm.trans hv))

end NcCubic.Paper.RelativeFibre.Descent
