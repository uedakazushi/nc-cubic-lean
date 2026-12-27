/- A-v66, first part of rem:pg-zero-restriction-leaf. The positive
centre chart without assumptions on the restrictions, for both
the ambient Poisson structure and that on the cubic. -/
module
public import NcCubic.PaperFamilyResidual
public import NcCubic.PaperFamilyResidualComponent

@[expose] public noncomputable section
namespace NcCubic.Paper
open MvPolynomial BlockRank JacobianBlocks AlgebraicGeometry CategoryTheory
open Geometry.CanonicalHypersurface
attribute [local instance] MvPolynomial.gradedAlgebra

namespace Residual
open Closure Integrals CubicLocus Log Fibres
variable {k n m : ℕ}

/-- The selected prime is uniquely determined by this leaf, even when
the saturated ideal has other components. -/
theorem Component.unique {f : Potentials (k+1) (m+1)} {x : Space (k+1) (m+1)}
    {S : Set (Point (k+1) (m+1))} {I J : Join.GrIdeal (BlockIndex (k+1) 1)}
    (h : Component f x S I) (h' : Component f x S J) : I = J :=
  HomogeneousIdeal.ext (h.reducedIdeal.symm.trans h'.reducedIdeal)

/-- In the one-block example the saturation itself is the unique
prime of the residual equation. -/
theorem residual_component {F : Poly 1 (m+1)} {f : Potentials 1 (m+1)}
    {hsum : F = ∑ s, part f s} (hf : ∀ s, (f s).IsHomogeneous 3) (hF : F.IsHomogeneous 3)
    {S : Set (Point 1 (m+1))} (hs : CubicLeaf hsum S) {x : Space 1 (m+1)}
    (hx : x ∈ coneOver S) (hx0 : x (.inr 0) ≠ 0)
    {Q : Poly 1 1} (e : Equation F (centerRatios x) Q) :
    Component f x S e.ideal ∧ saturate (fibreIdeal f x) (X (.inr 0)) = e.ideal.toIdeal := by
  constructor
  · obtain ⟨I,hI⟩ := selected hsum hf hF hs.leaf hx hx0
    have he : I = e.ideal := HomogeneousIdeal.ext (hI.reducedIdeal.symm.trans
      ((surface hf hF hs hx hx0 e).reducedIdeal.trans e.span.symm))
    exact he ▸ hI
  · have hp : F = part f 0 := by simpa using hsum
    have hz := cubic_cone hF hs hx
    have he : fibreIdeal f x = Ideal.span {pull (linear 1 (centerRatios x)) F} := by
      unfold fibreIdeal
      have h : centerEquations f (centerRatios x) (ratios f x) =
          fun _ : Fin 1 => pull (linear 1 (centerRatios x)) F := by
        funext i
        obtain rfl := Fin.eq_zero i
        simp [centerEquations,ratios,← hp,hz]
      rw [h]
      simp
    ext p
    rw [he,e.span,mem_saturate,e.saturated]

variable {F : Poly (k+1) (m+1)} {f : Potentials (k+1) (m+1)}

structure Selection (hsum : F = ∑ s, part f s) : Prop where
  every : ∀ S, SymplecticLeaf F f S → ∀ x ∈ coneOver S, x (.inr 0) ≠ 0 →
    ∃! I, Component f x S I
  ambient : Generically 0 fun x => x (.inr 0) ≠ 0 ∧
    ∃ S, x ∈ coneOver S ∧ SymplecticLeaf F f S ∧ ∃! I, Component f x S I
  cubic : Generically F fun x => x (.inr 0) ≠ 0 ∧ ∑ s, ratios f x s = 0 ∧
    ∃ S, x ∈ coneOver S ∧ CubicLeaf hsum S ∧ ∃! I, Component f x S I

theorem selection (hN : 5 ≤ 3*(k+1)+(m+1)) {hsum : F = ∑ s, part f s}
    {hf : ∀ s, (f s).IsHomogeneous 3} (hF : F.IsHomogeneous 3) (hp : Prime F)
    (hn : ∀ j, pderiv j F ≠ 0) (hl : Leaves n hsum hf) : Selection hsum := by
  have every (S) (hs : SymplecticLeaf F f S) (x) (hx : x ∈ coneOver S) (hx0 : x (.inr 0) ≠ 0) :
      ∃! I, Component f x S I := by
    obtain ⟨I,hI⟩ := selected hsum hf hF hs hx hx0
    exact ⟨I,hI,fun _ hJ => hJ.unique hI⟩
  obtain ⟨ha,hc⟩ := generic_pivot hN hf hsum hF hp hn (.inl 0) (fun _ h => (Sum.inl_ne_inr h).elim)
  have hmem (x : Space (k+1) (m+1)) (hx : x ≠ 0) (hr : RegularAt F x) :
      Projectivization.mk ℂ x hx ∈ ambientFibre F f hf
        (point (values (Log.system f) x) (((regular_iff hsum hf x).mp hr).2)) :=
    ⟨partialPoint_of_ne _,(rankAt_mk hF x hx).trans (regular_ranks hx hr).2⟩
  refine ⟨every,ha.mono ?_,hc.mono ?_⟩
  · rintro x _ hx ⟨hr,h0⟩
    have h0' : x (.inr 0) ≠ 0 := by simpa [Log.system] using h0
    have hm := hmem x hx hr
    have hs := hl.ambient _ _ hm
    exact ⟨h0',_,⟨hx,mem_connectedComponentIn hm⟩,hs,
      every _ hs x ⟨hx,mem_connectedComponentIn hm⟩ h0'⟩
  · rintro x hz hx ⟨hr,h0⟩
    have h0' : x (.inr 0) ≠ 0 := by simpa [Log.system] using h0
    obtain ⟨b,hb⟩ := (embedBase_range _ ((regular_iff hsum hf x).mp hr).2).mpr
      ((sumActive_values hsum x).trans hz)
    have hm : Projectivization.mk ℂ x hx ∈ cubicFibre F f hf b := by
      rw [hl.fibreEquality,hb]
      exact hmem x hx hr
    have hs := hl.cubic _ _ hm
    exact ⟨h0',ratio_sum hsum hz,_,⟨hx,mem_connectedComponentIn hm⟩,hs,
      every _ hs.leaf x ⟨hx,mem_connectedComponentIn hm⟩ h0'⟩

end Residual

theorem positive_centre_closure (n k m : ℕ) (hN : 5 ≤ n+2) (he : n+2 = 3*(k+1)+(m+1))
    (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3) (hne : F ≠ 0)
    (hs : Smooth (embedding F hF ≫ Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ (n+1)))
    (P : Trivector (n+2)) (b : Module.Basis (BlockIndex (k+1) (m+1)) ℂ (CoordinateSpace (n+2)))
    (f : Potentials (k+1) (m+1)) (hf : ∀ s, (f s).IsHomogeneous 3) (hP : HasBlockTrivector P b)
    (hsum : polynomialInBasis F b = ∑ s, part f s) :
    (∀ g q, polynomialInBasis (bracketFromCoefficients (contractionCoefficients F P) g q) b =
      blockBracket f (polynomialInBasis g b) (polynomialInBasis q b)) ∧
    Integrals.Leaves n hsum hf ∧ Residual.Selection hsum := by
  obtain ⟨hcov,hl⟩ := integrals n k (m+1) hN he F hF hne hs P b f hf hP hsum
  have hi := (smooth_iff_isolated_gradient F hF hne).mp hs
  exact ⟨hcov,hl,Residual.selection (he ▸ hN) (BlockHessian.homogeneous_in_basis hF b)
    (basis_prime (by omega) hF hi b) (basis_partials_ne hF hi b) hl⟩

end NcCubic.Paper
