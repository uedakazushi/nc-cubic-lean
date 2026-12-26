/- The local equation of the hypersurface in each standard frame. -/
module
public import NcCubic.LiftingRestrictedDivision
public import NcCubic.LiftingRestriction

@[expose] public noncomputable section
namespace NcCubic.Paper.Lifting
open AlgebraicGeometry CategoryTheory Geometry.ProjectiveCoordinateDerivatives
attribute [local instance] alg MvPolynomial.gradedAlgebra
set_option maxHeartbeats 650000

variable {n d : ℕ} (I : (P n).IdealSheafData) (F : Γ(line n d,⊤))

abbrev Xeq := divisor (line n d) F

theorem equation (j : Fin (n+1)) :
    (Xeq F).ideal (aff j) = Ideal.span {loc d j F} :=
  zeroScheme_ideal_of_trivialization (P n) (line n d) F (aff j) (coeff d j le_rfl) _ rfl

theorem chart_nonempty (j : Fin (n+1)) : Nonempty (coordinateOpen j) := by
  have := chart_domain j
  by_contra h
  apply zero_ne_one (α := Γ(P n,coordinateOpen j))
  exact empty_ext (fun ⟨x,hx⟩ => h ⟨⟨x,hx⟩⟩) _ _

theorem loc_ne (hn : F ≠ 0) (j : Fin (n+1)) : loc d j F ≠ 0 := by
  have := chart_nonempty j
  intro he
  apply hn
  apply eq_zero_of_map_le_top_eq_zero_of_isIntegral (line n d) F (U := coordinateOpen j)
  apply (coeff d j le_rfl).injective
  exact he.trans (map_zero _).symm

def Inside : Prop := Xeq F ≤ I

theorem loc_mem (hi : Inside I F) (j : Fin (n+1)) :
    loc d j F ∈ I.ideal (aff j) := by
  have h := hi (aff j)
  rwa [equation, Ideal.span_singleton_le_iff_mem] at h

theorem smooth_equation [Smooth (projection (Xeq F))] (j : Fin (n+1)) :
    Algebra.FormallySmooth ℂ (Γ(P n,coordinateOpen j) ⧸ Ideal.span {loc d j F}) := by
  rw [← equation]
  exact affine_smooth (base n) (Xeq F) (aff j)

theorem cancel_local (hn : F ≠ 0) (hi : Inside I F) [Smooth (projection (Xeq F))]
    (j : Fin (n+1)) (V : (P n).affineOpens) (h : V.1 ≤ coordinateOpen j)
    {b : Γ(P n,V.1)} {q : ℕ} :
    res h (loc d j F) * b ∈ (I.ideal V)^(q+1) ↔ b ∈ (I.ideal V)^q := by
  have := smooth_equation F j
  exact subopen_divide I j (loc_ne F hn j) (loc_mem I F hi j) V h

end NcCubic.Paper.Lifting
