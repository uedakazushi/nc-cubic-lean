/- The normal form in the explicit coordinate order x₁,x₂,x₃,u₁,u₂. -/
module
public import NcCubic.PaperClosure
public import NcCubic.PaperThreefoldLength
public import NcCubic.PaperSupport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace NcCubic.Paper.Threefold
open FermatThickening MvPolynomial AlgebraicGeometry CategoryTheory
open Geometry.CanonicalHypersurface BlockRank PlaneGradient CriticalCover
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev BI := BlockIndex 1 2

def order : Fin 5 ≃ BI where
  toFun := ![.inl (0,0),.inl (0,1),.inl (0,2),.inr 0,.inr 1]
  invFun := Sum.elim (fun p => ![0,1,2] p.2) ![3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro (⟨s,i⟩|j)
    · fin_cases s; fin_cases i <;> rfl
    · fin_cases j <;> rfl

def basis : Module.Basis BI ℂ (CoordinateSpace 5) := (Pi.basisFun ℂ _).reindex order

def tensor : Trivector 5 :=
  exteriorTrivectorEquiv 5 (exteriorPower.ιMulti ℂ 3 (fun j => basis (.inl (0,j))))

theorem block : HasBlockTrivector tensor basis := by
  rw [hasBlockTrivector_iff_exterior,tensor,LinearEquiv.symm_apply_apply,Fintype.sum_unique]
  rfl

def equation : CubicPolynomial 5 := C ((3 : ℂ)⁻¹) * ∑ i, X i ^ 3

def potentials : Potentials 1 2 := fun _ =>
  C ((3 : ℂ)⁻¹) * ((∑ j : Fin 2, X (.inr j)^3) + ∑ i : Fin 3, X (.inl i)^3)

theorem degree : equation.IsHomogeneous 3 :=
  (isHomogeneous_C _ _).mul (IsHomogeneous.sum _ _ _ fun _ _ => (isHomogeneous_X _ _).pow 3)

theorem degree_block (s : Fin 1) : (potentials s).IsHomogeneous 3 :=
  (isHomogeneous_C _ _).mul ((IsHomogeneous.sum _ _ _ fun _ _ =>
    (isHomogeneous_X _ _).pow 3).add (IsHomogeneous.sum _ _ _ fun _ _ =>
      (isHomogeneous_X _ _).pow 3))

theorem coord (i : Fin 5) : (∑ j : BI, C ((basis j) i) * X j) = X (order i) := by
  rw [Finset.sum_eq_single (order i)]
  · simp [basis]
  · intro j _ hj
    have hn : order.symm j ≠ i := mt order.symm_apply_eq.mp hj
    simp [basis,Ne.symm hn]
  · simp

theorem sum_block : total potentials = fermat 1 2 := by
  simp [potentials,total,fermat,Fintype.sum_prod_type,Active,blockVariable]

theorem in_basis : polynomialInBasis equation basis = total potentials := by
  rw [sum_block,polynomialInBasis,equation,map_mul,map_sum,fermat]
  simp only [map_pow,aeval_X,coord,aeval_C]
  rw [Equiv.sum_comp order (fun j => X j^3),Fintype.sum_sum_type,add_comm]
  rfl

theorem isolated : Degeneracy.Isolated (total potentials) := by
  rw [sum_block]
  intro x h
  funext a
  rcases a with i | j
  · simpa [fermat_active] using h (.inl i)
  · simpa [fermat_central] using h (.inr j)

theorem isolated_equation : HasIsolatedGradientZero equation :=
  (isolated_in_basis_iff equation basis).mp (in_basis.symm ▸ isolated)

theorem equation_ne : equation ≠ 0 := by
  intro he
  have hz := isolated_equation (fun _ => 1) (fun i => by rw [he,map_zero,map_zero])
  exact one_ne_zero (congrFun hz 0)

theorem smooth : Smooth (Geometry.CanonicalHypersurface.embedding equation degree ≫
    Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ 4) :=
  (smooth_iff_isolated_gradient (n := 3) equation degree equation_ne).mpr isolated_equation

def plane : CubicPolynomial 3 := C ((3 : ℂ)⁻¹) * ∑ i, X i^3

theorem plane_eq (s : Fin 1) : restrict (potentials s) = plane := by
  simp [restrict,potentials,plane]

theorem plane_degree : plane.IsHomogeneous 3 :=
  (isHomogeneous_C _ _).mul (IsHomogeneous.sum _ _ _ fun _ _ => (isHomogeneous_X _ _).pow 3)

theorem plane_isolated : HasIsolatedGradientZero plane := by
  intro x h
  funext i
  have hd : pderiv i plane = X i^2 := by
    simp [plane,pderiv_X,Pi.single_apply,mul_ite]
    rw [← mul_assoc,← map_ofNat (C : ℂ →+* CubicPolynomial 3),← map_mul,
      inv_mul_cancel₀ (by norm_num),map_one,one_mul]
  simpa [hd] using h i

theorem plane_ne : plane ≠ 0 := by
  intro he
  have hz := plane_isolated (fun _ => 1) (fun i => by rw [he,map_zero,map_zero])
  exact one_ne_zero (congrFun hz 0)

theorem planes : SmoothPlanes potentials := by
  refine ⟨degree_block,fun s => ?_⟩
  rw [SmoothPlane,plane_eq]
  exact ⟨plane_degree,plane_ne,(smooth_iff_isolated_gradient (n := 1)
    plane plane_degree plane_ne).mpr plane_isolated⟩

theorem jacobi : SatisfiesJacobi
    (bracketFromCoefficients (contractionCoefficients equation tensor)) :=
  normalForm_satisfiesJacobi _ _
    ⟨1,2,by decide,rfl,basis,potentials,degree_block,block,in_basis⟩

theorem closure_data : Integrals.Leaves 3
    (show total potentials = ∑ s, part potentials s from rfl) planes.1 ∧
    Closure.General (show total potentials = ∑ s, part potentials s from rfl) := by
  obtain ⟨_,hl,hc⟩ := closure 3 0 2 (by decide) rfl equation degree equation_ne smooth
    tensor basis potentials planes block in_basis
  suffices ∀ (F : Poly 1 2) (h : F = ∑ s, part potentials s),
      Integrals.Leaves 3 h planes.1 → Closure.General h →
      Integrals.Leaves 3 (show total potentials = ∑ s, part potentials s from rfl) planes.1 ∧
      Closure.General (show total potentials = ∑ s, part potentials s from rfl) from
    this _ in_basis hl hc
  rintro _ rfl h₁ h₂
  exact ⟨h₁,h₂⟩

end NcCubic.Paper.Threefold
