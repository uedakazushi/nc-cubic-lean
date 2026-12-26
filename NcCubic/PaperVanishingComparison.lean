/- Naturality under restriction of evaluation of local differential
forms, tested on wedges of exact differentials. -/
module

public import NcCubic.PaperVanishingBasicForm
public import NcCubic.PaperVanishingTensorSection
public import NcCubic.PaperVanishingCompatible

@[expose] public noncomputable section
namespace NcCubic.Paper.LowTwist
open AlgebraicGeometry CategoryTheory Opposite
open Variety (coeff res)

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) (p : ℕ)

structure Comparison where
  equiv : ∀ (U : X.Opens), IsAffineOpen U →
    Γ(differentialForms f p,U) ≃ₗ[Γ(X,U)] Forms (coeff f U) p
  basic : ∀ (U : X.Opens) (hU : IsAffineOpen U) (s : Fin p → Γ(X,U)),
    equiv U hU (basicForm f p s) = wedge (coeff f U) p s

namespace Comparison
variable {f p} (E : Comparison f p)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (P : Probe (coeff f U) p) (Q : Probe (coeff f V) p)

def atProbe (s : Γ(differentialForms f p,U)) : ℂ := P.value (E.equiv U hU s)

theorem atProbe_basic (s : Fin p → Γ(X,U)) : E.atProbe hU P (basicForm f p s) =
    (Matrix.of fun i j => (P.jet j (s i)).snd).det := by
  rw [atProbe,E.basic,Probe.value_wedge]

theorem atProbe_smul (c : Γ(X,U)) (s : Γ(differentialForms f p,U)) :
    E.atProbe hU P (c • s) = P.ev c * E.atProbe hU P s := by
  rw [atProbe,map_smul,Probe.value_smul]
  rfl

theorem atProbe_add (s t : Γ(differentialForms f p,U)) :
    E.atProbe hU P (s+t) = E.atProbe hU P s + E.atProbe hU P t := by
  unfold atProbe
  rw [map_add,map_add]

set_option maxHeartbeats 500000 in
theorem atProbe_res (hc : Compatible P Q (res h)) (s : Γ(differentialForms f p,U)) :
    E.atProbe hV Q (restrict _ h s) = E.atProbe hU P s := by
  obtain ⟨w,rfl⟩ := (E.equiv U hU).symm.surjective s
  induction w using forms_induction (coeff f U) p with
  | base s =>
    rw [← E.basic U hU s,LinearEquiv.symm_apply_apply,restrict,
      basicForm_restrict,atProbe_basic,atProbe_basic]
    apply congrArg Matrix.det
    ext i j
    exact congrArg TrivSqZeroExt.snd (hc.jets j (s i))
  | zero =>
    simp [atProbe,restrict]
  | add x y hx hy =>
    rw [map_add,show restrict _ h (_ + _) = _ from map_add _ _ _,atProbe_add,atProbe_add,hx,hy]
  | smul c x hx =>
    rw [map_smul,restrict,Scheme.Modules.map_smul,E.atProbe_smul hV Q,E.atProbe_smul hU P]
    exact congrArg₂ (· * ·) (hc.ev c) hx

end Comparison
end NcCubic.Paper.LowTwist
