/- The standard projective atlas for twisted differential forms. -/
module
public import NcCubic.PaperLogDescent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Log
open BlockRank MvPolynomial
variable {I : Type} {k m : ℕ}

/-- Change from a homogeneous frame to the frame with j-coordinate 1. -/
def normalize (j : BlockIndex k m) (x : Space k m) := (x j)⁻¹ • x

def changeTangent (j : BlockIndex k m) (x v : Space k m) : Space k m :=
  (x j)⁻¹ • v - (v j / x j ^ 2) • x

theorem normalize_apply (j : BlockIndex k m) (x : Space k m) (hx : x j ≠ 0) :
    normalize j x j = 1 := by simp [normalize,hx]

theorem changeTangent_apply (j : BlockIndex k m) (x v : Space k m) (hx : x j ≠ 0) :
    changeTangent j x v j = 0 := by
  simp only [changeTangent, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The displayed overlap map on tangent representatives is the derivative
of the usual projective coordinate change. -/
theorem hasDerivAt_normalize (j : BlockIndex k m) (x v : Space k m)
    (hx : x j ≠ 0) (i : BlockIndex k m) :
    HasDerivAt (fun t : ℂ => normalize j (x + t • v) i) (changeTangent j x v i) 0 := by
  have hd (l : BlockIndex k m) : HasDerivAt (fun t : ℂ => x l + t * v l) (v l) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const (v l)).const_add (x l)
  have h := (hd i).div (hd j) (by simpa)
  simp only [normalize, changeTangent, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [zero_mul, add_zero] at h
  convert h using 1
  · funext t
    simp [div_eq_inv_mul]
  · field_simp

/-- A regular section of the twisted differential forms in the standard
projective atlas. At a homogeneous frame x, tangent vectors are classes
modulo the line through x. Regularity is by polynomial coefficients on
the affine slices. The overlap identity uses the actual tangent transition
and the transition of 𝒪(D). This presentation also handles 0-forms. -/
structure Twisted (D : ℕ)
    (B : (x : Space k m) → (Space k m ⧸ ℂ ∙ x) [⋀^I]→ₗ[ℂ] ℂ) : Prop where
  regular : ∀ v : I → Space k m, ∃ Q : Poly k m, ∀ x,
    B x (fun i => (ℂ ∙ x).mkQ (v i)) = eval x Q
  transition : ∀ j x, x j ≠ 0 → ∀ v : I → Space k m,
    B (normalize j x) (fun i => (ℂ ∙ normalize j x).mkQ (changeTangent j x (v i))) =
      ((x j)⁻¹)^D * B x (fun i => (ℂ ∙ x).mkQ (v i))

/-- The pullback of a regular twisted form along the cubic immersion,
evaluated on the actual tangent space ker dF/ℂx at points of F = 0. -/
def onCubic (F : Poly k m)
    (B : (x : Space k m) → (Space k m ⧸ ℂ ∙ x) [⋀^I]→ₗ[ℂ] ℂ)
    (x : Space k m) : (tangent F x) [⋀^I]→ₗ[ℂ] ℂ :=
  (B x).compLinearMap (tangent F x).subtype

variable [Fintype I] [DecidableEq I]

theorem twisted_of_homogeneous {p : Unit ⊕ I → Poly k m} {d : Unit ⊕ I → ℕ}
    (h : ∀ i, (p i).IsHomogeneous (d i)) :
    Twisted (∑ i, d i) (quotientForm p) := by
  constructor
  · intro v
    obtain ⟨Q, hQ⟩ := contracted_regular p v
    exact ⟨Q, fun x => (quotientForm_apply p x v).trans (hQ x)⟩
  · intro j x hx v
    rw [quotientForm_apply p (normalize j x) (fun i => changeTangent j x (v i)),
      quotientForm_apply, ← contracted_smul h]
    apply insertFirst_congr
    intro i
    rw [Submodule.mem_span_singleton]
    refine ⟨-(v i j / x j), ?_⟩
    ext l
    simp only [normalize, changeTangent, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    field_simp
    ring

end NcCubic.Paper.Log
