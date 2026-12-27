/- The logarithmic expressions on the complements of the coordinate
and cubic divisors, evaluated from the unique global sections. -/
module
public import NcCubic.PaperLogSectionsVolume

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections
open AlgebraicGeometry CategoryTheory MvPolynomial BlockRank LowTwist
open Fibres.Weighted (ambient ambientToCoeff cubic cubicToCoeff cubicIdeal)
open Stacks.HomogeneousIdeal (quotientGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {k m p : ℕ}

open Fibres

def passiveOrder (k m : ℕ) : Fin (m+1+k) ≃ Base (k+1) m :=
  Fintype.equivOfCardEq (by simp [Base]; omega)

def Centered (F : Poly (k+1) (m+1)) (f : Potentials (k+1) (m+1))
    (hf : ∀ j, (f j).IsHomogeneous 3) : Prop :=
  ∃! β : Γ(ambientSheaf (k+1) (m+1) (m+1+k),⊤),
    AmbientForm F hf (passiveOrder k m) (firstCenter (k+1) m) β ∧
    ∀ a (x : Space (k+1) (m+1)) (ha : x a ≠ 0),
      (∀ i, x (.inr i) ≠ 0) → (∀ j, eval x (part f j) ≠ 0) →
      ∀ v : Base (k+1) m → Space (k+1) (m+1),
      ambientEval β a x ha (v ∘ passiveOrder k m) =
        ((∏ i, x (.inr i)) * ∏ j, eval x (part f j)) *
          (Matrix.of fun i j => Sum.elim
            (fun l : Fin m => dlog (X (.inr l.succ)) (X (.inr 0)) 1 x (v j))
            (fun r => dlog (part f r) (X (.inr 0)) 3 x (v j)) i).det

def Pure (F : Poly (k+1) 0) (f : Potentials (k+1) 0)
    (hf : ∀ j, (f j).IsHomogeneous 3) : Prop :=
  ∃! β : Γ(ambientSheaf (k+1) 0 k,⊤),
    AmbientForm F hf (Equiv.refl (Fin k)) (firstBlock k) β ∧
    ∀ a (x : Space (k+1) 0) (ha : x a ≠ 0), (∀ j, eval x (part f j) ≠ 0) →
      ∀ v : Fin k → Space (k+1) 0,
      ambientEval β a x ha v = 3 * (∏ j, eval x (part f j)) *
        (Matrix.of fun i j => dlog (part f i.succ) (part f 0) 1 x (v j)).det

def GlobalLogs {m : ℕ} : Poly (k+1) m → ∀ f : Potentials (k+1) m,
    (∀ j, (f j).IsHomogeneous 3) → Prop :=
  match m with
  | 0 => Pure
  | _+1 => Centered

theorem globalLogs {n : ℕ} {F : Poly (k+1) m} {f : Potentials (k+1) m}
    (hf : ∀ j, (f j).IsHomogeneous 3) (hsum : F = ∑ j, part f j)
    (hi : FirstIntegrals n F f hf) : GlobalLogs F f hf := by
  cases m with
  | zero =>
    obtain ⟨β,hβ,hu⟩ := ambient_unique hf (Equiv.refl (Fin k)) hsum hi (firstBlock k)
    refine ⟨β,⟨hβ,?_⟩,fun y hy => hu y hy.1⟩
    intro a x ha hz v
    exact (hβ.evaluation a x ha v).trans (withoutCenter hf x hz v)
  | succ m =>
    obtain ⟨β,hβ,hu⟩ := ambient_unique hf (passiveOrder k m) hsum hi (firstCenter (k+1) m)
    refine ⟨β,⟨hβ,?_⟩,fun y hy => hu y hy.1⟩
    intro a x ha hx hz v
    exact (hβ.evaluation a x ha v).trans (withCenter hf x hx hz v)

end NcCubic.Paper.Log.Sections
