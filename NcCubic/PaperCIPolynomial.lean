/- The Jacobian polynomial biderivation and its Casimirs. -/
module
public import NcCubic.PaperCIBorder
public import NcCubic.PaperCIJacobi

@[expose] public noncomputable section
namespace NcCubic.Paper.CIJacobian
open MvPolynomial JacobiCriterion
variable {N : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def row (d : L I → Fin N) (f : CubicPolynomial N) : L I → CubicPolynomial N :=
  fun i => pderiv (d i) f

variable (F : I → CubicPolynomial N) (d : L I → Fin N) (c : CubicPolynomial N)

def raw (f g : CubicPolynomial N) : CubicPolynomial N :=
  c * border (row d ∘ F) (row d f) (row d g)

theorem raw_skew (f g : CubicPolynomial N) : raw F d c f g = -raw F d c g f := by
  rw [raw,raw,border_skew,mul_neg]

theorem raw_add (f g h : CubicPolynomial N) :
    raw F d c (f+g) h = raw F d c f h + raw F d c g h := by
  have he : row d (f+g) = row d f + row d g := funext fun i => map_add (pderiv (d i)) f g
  rw [raw,he,border_add,mul_add]
  rfl

theorem raw_mul (f g h : CubicPolynomial N) :
    raw F d c (f*g) h = f * raw F d c g h + g * raw F d c f h := by
  have he : row d (f*g) = f • row d g + g • row d f := by
    funext i
    simp [row]
  simp only [raw,he,border_add,border_smul]
  ring

theorem raw_const (r : ℂ) (f : CubicPolynomial N) : raw F d c (C r) f = 0 := by
  rw [raw,show row d (C r) = 0 by funext; simp [row],border_zero,mul_zero]

def induced : PolynomialBracket ℂ (Fin N) where
  bracket := raw F d c
  add_left := raw_add F d c
  add_right f g h := by
    rw [raw_skew,raw_add,neg_add,← raw_skew F d c f g,← raw_skew F d c f h]
  mul_left := raw_mul F d c
  mul_right f g h := by
    rw [raw_skew,raw_mul,raw_skew F d c h f,raw_skew F d c g f]
    ring
  const_left := raw_const F d c
  const_right f r := by rw [raw_skew,raw_const,neg_zero]
  skew := raw_skew F d c

theorem induced_self (f : CubicPolynomial N) : (induced F d c).bracket f f = 0 := by
  change raw F d c f f = _
  rw [raw,border_self,mul_zero]

theorem central (i : I) (u : CubicPolynomial N) :
    (induced F d c).bracket (F i) u = 0 := by
  change c * border (row d ∘ F) ((row d ∘ F) i) (row d u) = 0
  rw [border_repeat,mul_zero]

theorem unused {a : Fin N} (ha : a ∉ Set.range d) (u : CubicPolynomial N) :
    (induced F d c).bracket (X a) u = 0 := by
  have he : row d (X a) = 0 := by
    funext j
    have h : a ≠ d j := fun he => ha ⟨j,he.symm⟩
    simp [row,pderiv_X,h]
  change raw F d c (X a) u = _
  rw [raw,he,border_zero,mul_zero]

theorem jacobi (e : I ↪ Fin N) (j : Fin 2 → Fin N)
    (he : (Matrix.of fun i k => pderiv (e k) (F i)).det ≠ 0) :
    SatisfiesJacobi (bracketFromCoefficients
      (coefficients (induced F (Sum.elim e j) c))) := by
  apply two_variables _ F e j he (induced_self _ _ _) (central _ _ _)
  intro l hl hk
  apply unused
  rintro ⟨i|i,hi⟩
  · exact hl ⟨i,hi⟩
  · exact hk ⟨i,hi⟩

end NcCubic.Paper.CIJacobian
