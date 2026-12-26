/- Relative equations on the actual exterior cube in increasing coordinates. -/
module
public import NcCubic.PaperJacobiBaseChange
public import NcCubic.Geometry.ConstantExterior
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public noncomputable section
namespace NcCubic.Paper.JacobiEquations
open MvPolynomial Geometry.KoszulCoordinates Geometry.ConstantExterior
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

abbrev Variables (N : ℕ) := Set.powersetCard (Fin N) 3
abbrev Parameters (N : ℕ) (A : Type*) [CommRing A] := MvPolynomial (Variables N) A
abbrev Exterior (N : ℕ) (A : Type*) [CommRing A] := ⋀[A]^3 (Fin N → A)

def basis (N : ℕ) (A : Type*) [CommRing A] : Module.Basis (Variables N) A (Exterior N A) :=
  (Pi.basisFun A (Fin N)).exteriorPower 3

def ordered (P : Exterior N A) : Array3 N A :=
  fun i j k => coefficient ![i,j,k] P

/-- All ordered entries of the universal alternating tensor, with one
independent parameter for each increasing triple. -/
def universal (N : ℕ) (A : Type*) [CommRing A] : Array3 N (Parameters N A) :=
  fun i j k => ∑ s, C (ordered (basis N A s) i j k) * X s

theorem universal_linear (i j k : Fin N) :
    (universal N A i j k).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  exact fun _ _ => isHomogeneous_C_mul_X _ _

theorem ordered_basis_map (f : A →+* B) (s : Variables N) (i j k : Fin N) :
    f (ordered (basis N A s) i j k) = ordered (basis N B s) i j k := by
  classical
  simp only [ordered, basis, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    coefficient_ιMulti, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro r c
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Function.comp_apply,
    Pi.basisFun_apply, Pi.single_apply]
  split_ifs <;> simp_all

theorem universal_map (f : A →+* B) :
    specialize (map f) (universal N A) = universal N B := by
  funext i j k
  simp only [specialize, universal, map_sum, map_mul, map_C, map_X, ordered_basis_map f]

def universalIdeal (F : MvPolynomial (Fin N) A) : Ideal (Parameters N A) :=
  equationsIdeal (map C F) (universal N A)

theorem universalIdeal_quadrics (F : MvPolynomial (Fin N) A) :
    ∃ s : Set (Parameters N A), s.Finite ∧ (∀ g ∈ s, g.IsHomogeneous 2) ∧
      universalIdeal F = Ideal.span s :=
  finite_quadrics F (universal N A) universal_linear

theorem universalIdeal_map (F : MvPolynomial (Fin N) A) (f : A →+* B) :
    universalIdeal (map f F) = Ideal.map (map f) (universalIdeal F) := by
  unfold universalIdeal
  rw [← equationsIdeal_map, universal_map, map_map, map_map]
  have h : (C : B →+* Parameters N B).comp f = (map f).comp C := by
    apply RingHom.ext
    intro a
    exact (map_C f a).symm
  rw [h]

variable [Algebra A B]

def parametersEquiv (N : ℕ) (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    (Parameters N A →ₐ[A] B) ≃ Exterior N B where
  toFun f := (basis N B).equivFun.symm (fun s => f (X s))
  invFun P := aeval ((basis N B).equivFun P)
  left_inv f := by
    apply MvPolynomial.algHom_ext
    intro s
    rw [aeval_X, LinearEquiv.apply_symm_apply]
  right_inv P := by
    simp only [aeval_X, LinearEquiv.symm_apply_apply]

theorem universal_specialize (f : Parameters N A →ₐ[A] B) :
    specialize f.toRingHom (universal N A) = ordered (parametersEquiv N A B f) := by
  funext i j k
  change f (∑ s, C (ordered (basis N A s) i j k) * X s) =
    coefficient ![i,j,k] ((basis N B).equivFun.symm (fun s => f (X s)))
  have hc (a : A) : f (C a) = algebraMap A B a := f.commutes a
  simp only [Module.Basis.equivFun_symm_apply, map_sum, map_mul, hc, map_smul, smul_eq_mul, ordered]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_comm]
  exact congrArg (f (X s) * ·) (ordered_basis_map (algebraMap A B) s i j k)

theorem universalIdeal_le_ker_iff (F : MvPolynomial (Fin N) A) (f : Parameters N A →ₐ[A] B) :
    universalIdeal F ≤ RingHom.ker f.toRingHom ↔
      ∀ t, self (map (algebraMap A B) F) (ordered (parametersEquiv N A B f)) t = 0 := by
  have hc : f.toRingHom.comp C = algebraMap A B := RingHom.ext fun a => f.commutes a
  rw [universalIdeal, le_ker_iff, universal_specialize, map_map, hc]

def quotientEquiv (I : Ideal (Parameters N A)) :
    ((Parameters N A ⧸ I) →ₐ[A] B) ≃
      {f : Parameters N A →ₐ[A] B // I ≤ RingHom.ker f.toRingHom} where
  toFun f := ⟨f.comp (Ideal.Quotient.mkₐ A I), by
    intro p hp
    change f (Ideal.Quotient.mk I p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]⟩
  invFun f := Ideal.Quotient.liftₐ I f.1 (fun p hp => f.2 hp)
  left_inv _ := Ideal.Quotient.algHom_ext A (Ideal.Quotient.liftₐ_comp I _ _)
  right_inv _ := Subtype.ext (Ideal.Quotient.liftₐ_comp I _ _)

/-- An explicit representing algebra for the Jacobi equations on the
exterior cube. The test algebra B need not be reduced or Noetherian. -/
def pointsEquiv (F : MvPolynomial (Fin N) A) :
    ((Parameters N A ⧸ universalIdeal F) →ₐ[A] B) ≃
      {P : Exterior N B // ∀ t, self (map (algebraMap A B) F) (ordered P) t = 0} :=
  (quotientEquiv (universalIdeal F)).trans
    ((parametersEquiv N A B).subtypeEquiv (universalIdeal_le_ker_iff F))


theorem ordered_complex (P : Exterior N ℂ) :
    ordered P = trivectorCoefficient (exteriorTrivectorEquiv N P) := by
  funext i j k
  exact coefficient_eq_trivectorCoefficient P i j k

theorem universalIdeal_complex_iff (F : CubicPolynomial N) (P : Exterior N ℂ) :
    universalIdeal F ≤ RingHom.ker
      ((parametersEquiv N ℂ ℂ).symm P).toRingHom ↔
      SatisfiesJacobi (bracketFromCoefficients
        (contractionCoefficients F (exteriorTrivectorEquiv N P))) := by
  rw [universalIdeal_le_ker_iff, Equiv.apply_symm_apply, ordered_complex,
    show algebraMap ℂ ℂ = RingHom.id ℂ from rfl, map_id,
    ← Schouten.self_eq_zero_iff _ (contraction_skew F _)]
  constructor
  · intro h
    funext i j k
    exact h (i,j,k)
  · rintro h ⟨i,j,k⟩
    exact congrFun (congrFun (congrFun h i) j) k

end NcCubic.Paper.JacobiEquations
