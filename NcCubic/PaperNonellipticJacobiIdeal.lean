/- Equality of the chart and polynomial Schouten ideals, with no radicals.
An injective linear comparison preserves all scalar equations, not just
their common zero set. -/
module

public import NcCubic.PaperNonellipticJacobiSections
public import NcCubic.PaperJacobiParameters
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite

@[expose] public noncomputable section
namespace NcCubic.Paper.JacobiRestriction
open MvPolynomial Geometry JacobiEquations AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Points (N : ℕ) := Parameters N ℂ →ₐ[ℂ] ℂ

variable {N : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Polynomial equations obtained by evaluation against all scalar
coordinates of the target. There is no choice of basis in this definition. -/
def scalarIdeal (f : Points N → V) : Ideal (Parameters N ℂ) :=
  Ideal.span {p | ∃ φ : V →ₗ[ℂ] ℂ, ∀ x, x p = φ (f x)}

theorem scalarIdeal_comp (f : Points N → V) (g : V →ₗ[ℂ] W) (hg : Function.Injective g) :
    scalarIdeal (fun x => g (f x)) = scalarIdeal f := by
  apply congrArg Ideal.span
  ext p
  constructor
  · rintro ⟨φ,hφ⟩
    exact ⟨φ.comp g,hφ⟩
  · rintro ⟨φ,hφ⟩
    refine ⟨φ.comp g.leftInverse, fun x => ?_⟩
    rw [LinearMap.comp_apply, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hg)]
    exact hφ x

def parameter (x : Points N) : Trivector N :=
  exteriorTrivectorEquiv N (parametersEquiv N ℂ ℂ x)

/-- Doubling gives the self-bracket convention of the universal ideal. -/
def diagonal (F : CubicPolynomial N) (hF : F.IsHomogeneous 3) (x : Points N) : space F :=
  jq F hF (parameter x) + jq F hF (parameter x)

def coordinate (F : CubicPolynomial N) (t : Index N) : space F →ₗ[ℂ] ℂ :=
  (lcoeff ℂ t.2).comp ((LinearMap.proj t.1.2.2).comp ((LinearMap.proj t.1.2.1).comp
    ((LinearMap.proj t.1.1).comp (space F).subtype)))

def equationPolynomial (F : CubicPolynomial N) (t : Index N) : Parameters N ℂ :=
  equation (map C F) (universal N ℂ) t

theorem equationPolynomial_eval (F : CubicPolynomial N) (hF : F.IsHomogeneous 3)
    (t : Index N) (x : Points N) :
    x (equationPolynomial F t) = coordinate F t (diagonal F hF x) := by
  have hc : x.toRingHom.comp C = RingHom.id ℂ := RingHom.ext fun a => x.commutes a
  change x.toRingHom _ = _
  rw [equationPolynomial, ← equation_map, universal_specialize, map_map, hc, map_id,
    ordered_complex]
  rfl

abbrev CubicIndex (N : ℕ) := Triple N × {d : Fin N →₀ ℕ // d.degree = 3}

def fullIndex (t : CubicIndex N) : Index N := (t.1,t.2.val)

def coordinates (F : CubicPolynomial N) : space F →ₗ[ℂ] (CubicIndex N → ℂ) :=
  LinearMap.pi (fun t => coordinate F (fullIndex t))

theorem coordinates_injective (F : CubicPolynomial N) :
    Function.Injective (coordinates F) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro J hJ
  have hv : Valid F J.val := J.property
  apply Subtype.ext
  funext i j k
  apply MvPolynomial.ext
  intro d
  by_cases h : d.degree = 3
  · exact congrFun hJ ((i,j,k),⟨d,h⟩)
  · change (J.val i j k).coeff d = 0
    by_contra hn
    apply h
    rw [Finsupp.degree_eq_weight_one]
    exact hv.degree i j k hn

theorem scalarIdeal_diagonal (F : CubicPolynomial N) (hF : F.IsHomogeneous 3) :
    scalarIdeal (diagonal F hF) = universalIdeal F := by
  classical
  let : Fintype {d : Fin N →₀ ℕ // d.degree = 3} :=
    (Finsupp.finite_of_degree_eq (σ := Fin N) 3).fintype
  apply le_antisymm
  · rw [← scalarIdeal_comp _ _ (coordinates_injective F)]
    apply Ideal.span_le.mpr
    rintro p ⟨φ,hφ⟩
    let f (t : CubicIndex N) := equationPolynomial F (fullIndex t)
    have he : p = ∑ t : CubicIndex N, C (φ (Pi.single t 1)) * f t := by
      apply MvPolynomial.funext
      intro v
      let x : Points N := aeval v
      change eval v p = _
      rw [← aeval_eq_eval v]
      change x p = x _
      rw [hφ]
      change φ (coordinates F (diagonal F hF x)) = _
      rw [← (Pi.basisFun ℂ (CubicIndex N)).sum_repr (coordinates F (diagonal F hF x)),
        map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro t _
      have hc (a : ℂ) : x (C a) = a := x.commutes a
      rw [map_smul, Pi.basisFun_apply, Pi.basisFun_repr, map_mul, hc, smul_eq_mul,
        show f t = equationPolynomial F (fullIndex t) from rfl, equationPolynomial_eval F hF, mul_comm]
      rfl
    rw [he]
    apply Ideal.sum_mem
    intro t _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))
  · apply Ideal.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact Ideal.subset_span ⟨coordinate F t,equationPolynomial_eval F hF t⟩

section Geometry
variable {n : ℕ} {Z : Scheme} (ι : Z ⟶ ProjectiveAmbient n) [IsClosedImmersion ι]
    (G : CubicPolynomial (n+1)) (hG : G.IsHomogeneous 3)
    (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (homogeneousSubmodule (Fin (n+1)) ℂ) ι = Ideal.span {G})

/-- The Schouten self-bracket is twice the Jacobiator. These tests use
the actual sheaf bracket on the standard opens. -/
def geometricIdeal (A : Points (n+1) → StructureSheafBracket Z) : Ideal (Parameters (n+1) ℂ) :=
  scalarIdeal (fun x => chartValues G hG ι hideal (A x) + chartValues G hG ι hideal (A x))

theorem geometricIdeal_eq (hN : 5 ≤ n+1) (hG0 : G ≠ 0) (hiso : HasIsolatedGradientZero G)
    (A : Points (n+1) → StructureSheafBracket Z)
    (hA : ∀ x U a b, (A x).bracket U a b =
      (hypersurfaceGlobalBracket ι G (parameter x) hG hideal).bracket U a b) :
    geometricIdeal ι G hG hideal A = universalIdeal G := by
  rw [← scalarIdeal_diagonal G hG,
    ← scalarIdeal_comp _ _ (toCharts_injective G hN hG0 hG hiso)]
  apply congrArg scalarIdeal
  funext x
  rw [chart_values_standard G hG ι hideal _ _ (hA x), diagonal, map_add]

end Geometry
end NcCubic.Paper.JacobiRestriction
