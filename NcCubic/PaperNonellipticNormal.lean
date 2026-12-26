/- Weighted two-block normal forms. Scaling the first vector in each
block also scales that coordinate in its potential. -/
module

public import NcCubic.PaperNonellipticCoordinates
public import NcCubic.BlockContraction
public import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Nonelliptic
open MvPolynomial Module Kind

abbrev BI := BlockIndex 2 1
abbrev Local := Fin 3 ⊕ Fin 1

def position : Index ≃ BI where
  toFun := ![.inl (0,0), .inl (0,1), .inl (0,2), .inl (1,0),
    .inl (1,1), .inl (1,2), .inr 0]
  invFun := Sum.elim (fun p => ![![0,1,2], ![3,4,5]] p.1 p.2) (fun _ => 6)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro (⟨s,i⟩ | j)
    · fin_cases s <;> fin_cases i <;> rfl
    · fin_cases j; rfl

def weights (w : Fin 2 → ℂ) : BI → ℂ :=
  Sum.elim (fun p => if p.2 = 0 then w p.1 else 1) (fun _ => 1)

theorem weights_unit (w : Fin 2 → ℂ) (hw : ∀ s, w s ≠ 0) (i : BI) :
    IsUnit (weights w i) := by
  rcases i with (⟨s,j⟩ | u)
  · by_cases h : j = 0 <;> simp [weights, h, hw]
  · exact isUnit_one

def scaledBasis (w : Fin 2 → ℂ) (hw : ∀ s, w s ≠ 0) : Basis BI ℂ (CoordinateSpace 7) :=
  ((Pi.basisFun ℂ Index).reindex position).isUnitSMul (weights_unit w hw)

theorem scaledBasis_apply (w : Fin 2 → ℂ) (hw : ∀ s, w s ≠ 0) (i : BI) :
    scaledBasis w hw i = weights w i • Pi.single (position.symm i) 1 := by
  simp [scaledBasis, Basis.isUnitSMul_apply]

theorem member_block (w : Fin 2 → ℂ) (hw : ∀ s, w s ≠ 0) :
    HasBlockTrivector (member w) (scaledBasis w hw) := by
  intro α
  rw [Fin.sum_univ_two, member, add_apply, smul_apply,
    smul_apply, volume, volume, exteriorTrivectorEquiv_volume,
    exteriorTrivectorEquiv_volume]
  have he (s : Fin 2) (c : Col) (hc : frame (triple c) =
      fun j => Pi.single (position.symm (.inl (s,j))) (1:ℂ)) :
      w s • Matrix.det (Matrix.of (fun i j : Fin 3 => α i (frame (triple c) j))) =
      Matrix.det (Matrix.of (fun i j : Fin 3 => α i (scaledBasis w hw (.inl (s,j))))) := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp [hc, scaledBasis_apply, weights]
    ring
  exact congrArg₂ (· + ·)
    (he 0 0 (by funext j; fin_cases j <;> rfl))
    (he 1 31 (by funext j; fin_cases j <;> rfl))

def singularPart {R : Type*} [CommRing R] (ε : Kind) (x y z : R) : R :=
  match ε with
  | node => x * y * z + y ^ 3 + z ^ 3
  | cusp => x * z ^ 2 + y ^ 3

def localX (w : Fin 2 → ℂ) (s : Fin 2) : MvPolynomial Local ℂ :=
  C (w s) * X (.inl 0)

def potential (ε : Kind) (w : Fin 2 → ℂ) (s : Fin 2) : MvPolynomial Local ℂ :=
  let x := localX w s
  let y := X (R := ℂ) (Sum.inl 1 : Local)
  let z := X (R := ℂ) (Sum.inl 2 : Local)
  let u := X (R := ℂ) (Sum.inr 0 : Local)
  if s = 0 then singularPart ε x y z + u * x ^ 2 + u ^ 3
  else x ^ 3 + y ^ 3 + z ^ 3 + u * (x ^ 2 + y ^ 2 + z ^ 2)

theorem potential_homogeneous (ε : Kind) (w : Fin 2 → ℂ) (s : Fin 2) :
    (potential ε w s).IsHomogeneous 3 := by
  have hx : (localX w s).IsHomogeneous 1 := isHomogeneous_C_mul_X _ _
  have hy := isHomogeneous_X ℂ (Sum.inl 1 : Local)
  have hz := isHomogeneous_X ℂ (Sum.inl 2 : Local)
  have hu := isHomogeneous_X ℂ (Sum.inr 0 : Local)
  unfold potential
  dsimp only
  split
  · refine (IsHomogeneous.add (IsHomogeneous.add ?_ (hu.mul (hx.pow 2))) (hu.pow 3))
    cases ε with
    | node => exact ((((hx.mul hy).mul hz).add (hy.pow 3)).add (hz.pow 3))
    | cusp => exact (hx.mul (hz.pow 2)).add (hy.pow 3)
  · exact ((((hx.pow 3).add (hy.pow 3)).add (hz.pow 3))).add
      (hu.mul (((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)))

theorem scaledCoordinate (w : Fin 2 → ℂ) (hw : ∀ s, w s ≠ 0) (i : Index) :
    (∑ j : BI, C ((scaledBasis w hw j) i) * X j) =
      C (weights w (position i)) * X (position i) := by
  rw [Finset.sum_eq_single (position i)]
  · simp [scaledBasis_apply]
  · intro j _ hj
    have hn : position.symm j ≠ i := mt position.symm_apply_eq.mp hj
    simp [scaledBasis_apply, Ne.symm hn]
  · simp

theorem potential_sum (ε : Kind) (w : Fin 2 → ℂ) (hw : ∀ s, w s ≠ 0) :
    polynomialInBasis (cubic ε) (scaledBasis w hw) =
      ∑ s, rename (blockVariable s) (potential ε w s) := by
  rw [polynomialInBasis, Fin.sum_univ_two]
  simp only [scaledCoordinate]
  cases ε <;>
    simp [cubic, coord, potential, localX, singularPart, blockVariable,
      position, weights] <;>
    ring

theorem member_normal (ε : Kind) (w : Fin 2 → ℂ) (hw : ∀ s, w s ≠ 0) :
    HasBlockNormalForm (cubic ε) (member w) :=
  ⟨2,1,by decide,rfl,scaledBasis w hw,potential ε w,potential_homogeneous ε w,
    member_block w hw,potential_sum ε w hw⟩

theorem member_jacobi (ε : Kind) (w : Fin 2 → ℂ) (hw : ∀ s, w s ≠ 0) :
    SatisfiesJacobi (bracketFromCoefficients (contractionCoefficients (cubic ε) (member w))) :=
  normalForm_satisfiesJacobi _ _ (member_normal ε w hw)

end NcCubic.Paper.Nonelliptic
