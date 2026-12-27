/- The two ambient dlog identities of A-v66, prop:pg-log, as
equalities of sections on the complements of the displayed factors.
The order of the passive coordinates and cubic forms is the same
as for the determinant formulas. -/
module
public import NcCubic.PaperLogSectionsDLogAtlas
public import NcCubic.PaperLogSectionsFormula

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

variable {I : Type} [Fintype I] [DecidableEq I]
    {F : Poly (k+1) m} {f : Potentials (k+1) m}
    {hf : ∀ j, (f j).IsHomogeneous 3}

def DLog (hf : ∀ j, (f j).IsHomogeneous 3) (s : Fin p ≃ I)
    (e : Unit ⊕ I ≃ Base (k+1) m) (c : ℕ) (w : Base (k+1) m → ℕ)
    (β : Γ(ambientSheaf (k+1) m p,⊤)) : Prop :=
  (ambientModel (k+1) m).atlas.Logarithmic (ambientToCoeff (k+1) m) (3*(k+1)+m)
    (degrees (weight ∘ order s e))
    ((ambientModel (k+1) m).tuple (homogeneous_ambient hf (order s e)))
    c (degrees (w ∘ order s e)) β

theorem AmbientForm.dlog {s : Fin p ≃ I} {e : Unit ⊕ I ≃ Base (k+1) m}
    {β : Γ(ambientSheaf (k+1) m p,⊤)} (hβ : AmbientForm F hf s e β)
    (c : ℕ) (w : Base (k+1) m → ℕ) (hw : w (e (.inl ())) = 1)
    (hd : ∀ j, weight j = c * w j) :
    DLog hf s e c w β := by
  refine (ambientModel (k+1) m).atlas.logarithmic (ambientToCoeff (k+1) m) (3*(k+1)+m)
    (degrees (weight ∘ order s e)) ((ambientModel (k+1) m).tuple (homogeneous_ambient hf (order s e)))
    c (degrees (w ∘ order s e)) (fun i => hd (order s e ((firstIndex p).symm i))) ?_
    hβ.coefficients
  have hzero : (firstIndex p).symm 0 = .inl () := (firstIndex p).symm_apply_apply (.inl ())
  change w (order s e ((firstIndex p).symm 0)) = 1
  rw [hzero]
  exact hw

/-- When there is a passive coordinate it is the first factor,
the common coefficient is one, and the ratio exponents are 1 for
the other passive coordinates and 3 for the cubics. -/
def CenteredSheaf (F : Poly (k+1) (m+1)) (f : Potentials (k+1) (m+1))
    (hf : ∀ j, (f j).IsHomogeneous 3) : Prop :=
  ∃! β : Γ(ambientSheaf (k+1) (m+1) (m+1+k),⊤),
    AmbientForm F hf (passiveOrder k m) (firstCenter (k+1) m) β ∧
    DLog hf (passiveOrder k m) (firstCenter (k+1) m) 1 weight β

/-- With only cubic factors, all ratio exponents are one and the
common coefficient is three. -/
def PureSheaf (F : Poly (k+1) 0) (f : Potentials (k+1) 0)
    (hf : ∀ j, (f j).IsHomogeneous 3) : Prop :=
  ∃! β : Γ(ambientSheaf (k+1) 0 k,⊤),
    AmbientForm F hf (Equiv.refl (Fin k)) (firstBlock k) β ∧
    DLog hf (Equiv.refl (Fin k)) (firstBlock k) 3 (fun _ => 1) β

def SheafLogs {m : ℕ} : Poly (k+1) m → ∀ f : Potentials (k+1) m,
    (∀ j, (f j).IsHomogeneous 3) → Prop :=
  match m with
  | 0 => PureSheaf
  | _+1 => CenteredSheaf

theorem GlobalLogs.sheafLogs (h : GlobalLogs F f hf) : SheafLogs F f hf := by
  cases m with
  | zero =>
    obtain ⟨β,⟨hβ,_⟩,_⟩ : Pure F f hf := h
    refine ⟨β,⟨hβ,hβ.dlog 3 (fun _ => 1) rfl ?_⟩,?_⟩
    · rintro (i|i)
      · exact Fin.elim0 i
      · rfl
    · exact fun β' hβ' => (ambient_section hf _).unique hβ'.1.coefficients hβ.coefficients
  | succ m =>
    obtain ⟨β,⟨hβ,_⟩,_⟩ : Centered F f hf := h
    refine ⟨β,⟨hβ,hβ.dlog 1 weight rfl (fun _ => (one_mul _).symm)⟩,?_⟩
    exact fun β' hβ' => (ambient_section hf _).unique hβ'.1.coefficients hβ.coefficients

end NcCubic.Paper.Log.Sections
