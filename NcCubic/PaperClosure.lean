/- A-v66, prop:pg-leaf-closure. We prove primeness by cutting at
infinity and compute the vanishing ideal on each individual analytic
component via a flag of prime ideals in its analytic cone germ. -/
module
public import NcCubic.PaperClosureFibre
public import NcCubic.PaperIntegrals

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry CategoryTheory Geometry.CanonicalHypersurface
open BlockRank JacobianBlocks MvPolynomial CriticalCover CubicLocus
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Closure
open Fibres Integrals Log
variable {k m n : ℕ} {F : Poly (k+1) m} {f : Potentials (k+1) m}

/-- Every regular leaf meeting the indicated chart has the given closure.
Existence of these leaves and closure descriptions is also asserted
on dense opens, separately for the ambient space and for X. -/
structure General (hsum : F = ∑ s, part f s) : Prop where
  every : ∀ S, SymplecticLeaf F f S → ∀ x ∈ coneOver S,
    eval x (system f (pivot k m)) ≠ 0 → Description f S x
  ambient : Generically 0 (fun x => eval x (system f (pivot k m)) ≠ 0 ∧
    ∃ S, x ∈ coneOver S ∧ SymplecticLeaf F f S ∧ Description f S x)
  cubic : Generically F (fun x => eval x (system f (pivot k m)) ≠ 0 ∧
    ∑ s, ratios f x s = 0 ∧ ∃ S, x ∈ coneOver S ∧ CubicLeaf hsum S ∧ Description f S x)

theorem general (hN : 5 ≤ 3*(k+1)+m) (hsum : F = ∑ s, part f s)
    (hF : F.IsHomogeneous 3) (hp : Prime F) (hn : ∀ j, pderiv j F ≠ 0)
    (h : SmoothPlanes f) (hl : Leaves n hsum h.1) : General hsum := by
  have hpiv (s : Fin (k+1)) (he : pivot k m = .inr s) : m = 0 := by
    cases m with
    | zero => rfl
    | succ m => exact (Sum.inl_ne_inr he).elim
  obtain ⟨ha,hc⟩ := generic_pivot hN h.1 hsum hF hp hn _ hpiv
  have hmem (x : Space (k+1) m) (hx : x ≠ 0) (hr : RegularAt F x) :
      Projectivization.mk ℂ x hx ∈ ambientFibre F f h.1
        (point (values (system f) x) (((regular_iff hsum h.1 x).mp hr).2)) :=
    ⟨partialPoint_of_ne _,(rankAt_mk hF x hx).trans (regular_ranks hx hr).2⟩
  refine ⟨fun S hs _ => description hsum hF h hs, ha.mono ?_, hc.mono ?_⟩
  · rintro x _ hx ⟨hr,he⟩
    have hm := hmem x hx hr
    have hs := hl.ambient _ _ hm
    refine ⟨he,_,⟨hx,mem_connectedComponentIn hm⟩,hs,?_⟩
    exact description hsum hF h hs ⟨hx,mem_connectedComponentIn hm⟩ he
  · rintro x hz hx ⟨hr,he⟩
    obtain ⟨b,hb⟩ := (embedBase_range _ ((regular_iff hsum h.1 x).mp hr).2).mpr
      ((sumActive_values hsum x).trans hz)
    have hm : Projectivization.mk ℂ x hx ∈ cubicFibre F f h.1 b := by
      rw [hl.fibreEquality,hb]
      exact hmem x hx hr
    have hs := hl.cubic _ _ hm
    refine ⟨he,ratio_sum hsum hz,_,⟨hx,mem_connectedComponentIn hm⟩,hs,?_⟩
    exact description hsum hF h hs.leaf ⟨hx,mem_connectedComponentIn hm⟩ he

end Closure

def ClosureStatement : Prop :=
  ∀ (n k m : ℕ), 5 ≤ n+2 → n+2 = 3*(k+1)+m →
  ∀ (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3), F ≠ 0 →
    Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)) →
    ∀ (P : Trivector (n+2)) (b : Module.Basis (BlockIndex (k+1) m) ℂ (CoordinateSpace (n+2)))
      (f : Potentials (k+1) m) (h : SmoothPlanes f), HasBlockTrivector P b →
    ∀ hsum : polynomialInBasis F b = ∑ s, part f s,
    (∀ g q, polynomialInBasis (bracketFromCoefficients (contractionCoefficients F P) g q) b =
      blockBracket f (polynomialInBasis g b) (polynomialInBasis q b)) ∧
    Integrals.Leaves n hsum h.1 ∧ Closure.General hsum

theorem closure : ClosureStatement := by
  intro n k m hN he F hF hne hs P b f h hP hsum
  obtain ⟨hcov,hl⟩ := integrals n k m hN he F hF hne hs P b f h.1 hP hsum
  have hi := (smooth_iff_isolated_gradient F hF hne).mp hs
  exact ⟨hcov,hl,Closure.general (he ▸ hN) hsum (BlockHessian.homogeneous_in_basis hF b)
    (basis_prime (by omega) hF hi b) (basis_partials_ne hF hi b) h hl⟩

end NcCubic.Paper
