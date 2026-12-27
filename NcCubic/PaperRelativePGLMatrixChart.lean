/- The coordinate ring on each mixed chart of PGL. -/
module
public import NcCubic.PaperRelativeGroupYoneda
public import NcCubic.PaperRelativePGLFree

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open MvPolynomial
open RelativeGroup (Entry away yoneda)
variable {N : ℕ}

def coordinates (N : ℕ) : Point N (RingOf N) := points N _ (AlgHom.id ℂ _)

def slot (i j : Entry N) : RingOf N := mixed (coordinates N).val i j

abbrev FreeRing (i : Entry N) := MvPolynomial (Other i) ℂ
def delta (i j : Entry N) : FreeRing i := condition i j X

abbrev MixedChart (i j : Entry N) := Localization.Away (slot i j)
abbrev FreeChart (i j : Entry N) := Localization.Away (delta i j)

variable (i j : Entry N) (A : Type) [CommRing A] [Algebra ℂ A]

def mixedPointsEquiv : (MixedChart i j →ₐ[ℂ] A) ≃ MixedPoints i j A :=
  (away (slot i j) A).trans ((points N A).subtypeEquiv fun _ => Iff.rfl)

def freeHom : (FreeRing i →ₐ[ℂ] A) ≃ (Other i → A) where
  toFun f k := f (X k)
  invFun := aeval
  left_inv f := by ext; simp
  right_inv x := funext (aeval_X x)

def freePointsEquiv : (FreeChart i j →ₐ[ℂ] A) ≃ FreePoints i j A :=
  (away (delta i j) A).trans ((freeHom i A).subtypeEquiv fun f => by
    change IsUnit (f.toRingHom (condition i j X)) ↔ IsUnit (condition i j _)
    rw [condition_map]
    rfl)

def chartEquiv : (MixedChart i j →ₐ[ℂ] A) ≃ (FreeChart i j →ₐ[ℂ] A) :=
  ((mixedPointsEquiv i j A).trans (Equiv.ofBijective select (select_bijective i j A))).trans
    (freePointsEquiv i j A).symm

theorem chartEquiv_spec (f : MixedChart i j →ₐ[ℂ] A) :
    freePointsEquiv i j A (chartEquiv i j A f) = select (mixedPointsEquiv i j A f) :=
  (freePointsEquiv i j A).apply_symm_apply _

def chart : MixedChart i j ≃ₐ[ℂ] FreeChart i j :=
  yoneda (chartEquiv i j) (by
    intro D E _ _ _ _ f g
    apply (freePointsEquiv i j E).injective
    rw [chartEquiv_spec]
    apply Subtype.ext
    change _ = g ∘ (freePointsEquiv i j D (chartEquiv i j D f)).val
    rw [chartEquiv_spec]
    exact select_natural _ _ g rfl)

end NcCubic.Paper.RelativePGL
