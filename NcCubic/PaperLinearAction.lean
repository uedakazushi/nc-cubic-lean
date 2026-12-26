/- From pointwise linearization to the full automorphism group over
Spec ℂ. Projective transformations act faithfully without any
linearization assumption. Surjectivity alone uses that assumption. -/
module
public import NcCubic.PaperLinearActionIso
public import NcCubic.PaperLinearActionEquality

@[expose] public noncomputable section
namespace NcCubic.Paper.LinearAction
open AlgebraicGeometry CategoryTheory Geometry Family
open ProjectiveAut (group lift project_lift)
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (F : Equation (n+1) ℂ)

theorem represents_act (p : group F) {M : GLN (n+1) ℂ}
    (he : Matrix.ProjGenLinGroup.mk M = p.val) : Represents F (act F p) M.val :=
  (act_represents F p).of_mk_eq F ((project_lift F p).trans he.symm)

/-- Restriction of the linear projective stabilizer to the smooth cubic,
as algebraic automorphisms over the base. -/
def action (hN : 3 ≤ n+1) : group F →* Aut (over F) where
  toFun := act F
  map_one' := (represents_act F 1 (M := 1) (map_one _)).unique F (by omega)
    (Represents.identity F)
  map_mul' p q := by
    have he : Matrix.ProjGenLinGroup.mk ((lift F p).1 * (lift F q).1) = (p*q).val :=
      (map_mul _ _ _).trans (congrArg₂ (· * ·) (project_lift F p) (project_lift F q))
    exact (represents_act F (p*q) he).unique F (by omega)
      ((act_represents F p).mul F (act_represents F q))

theorem faithful (hN : 3 ≤ n+1) : Function.Injective (action F hN) := by
  apply (injective_iff_map_eq_one _).mpr
  intro p hp
  have h : Represents F (action F hN p) (lift F p).1.val := act_represents F p
  rw [hp] at h
  exact Subtype.ext ((project_lift F p).symm.trans (h.mk_one F hN))

theorem onto (hN : 3 ≤ n+1) (hLin : Linear F) : Function.Surjective (action F hN) := by
  intro φ
  obtain ⟨g,hg⟩ := hLin φ
  obtain ⟨k,hk⟩ := hLin φ⁻¹
  obtain ⟨M,rfl⟩ := hg.unit F hN hk
  let p : group F := ⟨Matrix.ProjGenLinGroup.mk M,hg.member F hN⟩
  exact ⟨p,(represents_act F p (M := M) rfl).unique F (by omega) hg⟩

/-- The only extra hypothesis for this equivalence is linearization on
complex points, with no a priori invertibility requirement. -/
def equivalence (hN : 5 ≤ n+1) (hLin : Linear F) : Aut (over F) ≃* group F :=
  (MulEquiv.ofBijective (action F (by omega)) ⟨faithful F _,onto F _ hLin⟩).symm

theorem equivalence_symm (hN : 5 ≤ n+1) (hLin : Linear F) (p : group F) :
    (equivalence F hN hLin).symm p = act F p := rfl

theorem equivalence_iff (hN : 5 ≤ n+1) (hLin : Linear F)
    (φ : Aut (over F)) (M : GLN (n+1) ℂ) :
    (equivalence F hN hLin φ).val = Matrix.ProjGenLinGroup.mk M ↔ Represents F φ M.val := by
  constructor
  · intro he
    have h := represents_act F (equivalence F hN hLin φ) he.symm
    rwa [← equivalence_symm F hN hLin,MulEquiv.symm_apply_apply] at h
  · intro h
    let p : group F := ⟨Matrix.ProjGenLinGroup.mk M,h.member F (by omega)⟩
    have he : (equivalence F hN hLin).symm p = φ :=
      (represents_act F p (M := M) rfl).unique F (by omega) h
    have hv : equivalence F hN hLin φ = p := by rw [← he,MulEquiv.apply_symm_apply]
    exact congrArg Subtype.val hv

theorem equivalence_represents (hN : 5 ≤ n+1) (hLin : Linear F) (φ : Aut (over F)) :
    Represents F φ (lift F (equivalence F hN hLin φ)).1.val :=
  (equivalence_iff F hN hLin φ _).mp (project_lift F _).symm

end NcCubic.Paper.LinearAction
