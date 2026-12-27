/- The skew bracket on the adapted affine charts, as sections of the
structure sheaf on the original projective space. -/
module
public import NcCubic.PaperBondalRatioFraction
public import NcCubic.PaperFibresCoordinates
public import NcCubic.DegeneracySheaf
public import NcCubic.BlockContraction
public import NcCubic.Geometry.CanonicalImmersionBracket
public import NcCubic.Geometry.AmbientProjectiveRelative
public import NcCubic.Geometry.ProjectiveCotangentRank

@[expose] public noncomputable section
namespace NcCubic.Paper.BondalRatio
open AlgebraicGeometry CategoryTheory MvPolynomial Geometry Geometry.CotangentCoordinates
open Fibres.Weighted.Coordinates Degeneracy DegreeOneChart BlockRank JacobianBlocks
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n k m : ℕ}
variable (F : CubicPolynomial (n+2)) (hF : F.IsHomogeneous 3) (P : Trivector (n+2))
variable (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+2)))

/-- Pull the adapted chart back to the original projective space. -/
abbrev pull (a : BlockIndex k m) : (ProjectiveAmbient (n+1)).Opens :=
  (ambientIso b).inv ⁻¹ᵁ (chart a).1

/-- Dehomogenized block polynomials on that open. -/
def q (a : BlockIndex k m) : Poly k m →+* Γ(ProjectiveAmbient (n+1), pull b a) :=
  ((ambientIso b).inv.app (chart a).1).hom.comp (normalize a)

theorem linear (a : BlockIndex k m) : (backward b (X a)).IsHomogeneous 1 :=
  (backward b).map_mem (isHomogeneous_X ℂ a)

theorem pull_eq (a : BlockIndex k m) :
    pull b a = Proj.basicOpen (homogeneousSubmodule (Fin (n+2)) ℂ) (backward b (X a)) :=
  rfl

private theorem dehom_backward (a : BlockIndex k m) (r : Poly k m) :
    Away.map (backward b) (X a) (dehom (grading k m) (isHomogeneous_X ℂ a) r) =
      dehom (homogeneousSubmodule (Fin (n+2)) ℂ) (linear b a) (backward b r) := by
  induction r using DirectSum.Decomposition.inductionOn (grading k m) with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | @homogeneous d r =>
    rw [dehom_of_mem _ _ r.property,Away.map_mk]
    exact (dehom_of_mem _ _ ((backward b).map_mem r.property)).symm

theorem q_linearChart (a : BlockIndex k m) (r : Poly k m) :
    q b a r = linearChart (linear b a) (backward b r) := by
  have h := Proj.awayToSection_comp_appLE (backward b)
    (Proj.irrelevant_le_map_of_surjective _ (onto_backward b)) (isHomogeneous_X ℂ a)
  erw [Scheme.Hom.appLE_eq_app] at h
  have he := congrArg (fun f => f.hom (dehom (grading k m) (isHomogeneous_X ℂ a) r)) h
  simp only [CommRingCat.hom_comp,RingHom.comp_apply,CommRingCat.hom_ofHom,dehom_backward] at he
  rw [linearChart,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    homogeneousSectionsEquiv_apply]
  exact he

theorem q_polynomialInBasis (a : BlockIndex k m) (u : CubicPolynomial (n+2)) :
    q b a (polynomialInBasis u b) = linearChart (linear b a) u := by
  change q b a (forward b u) = _
  rw [q_linearChart,cancel]

theorem pull_affine (a : BlockIndex k m) : IsAffineOpen (pull b a) :=
  Proj.isAffineOpen_basicOpen _ _ (linear b a) Nat.one_pos

theorem q_surjective (a : BlockIndex k m) : Function.Surjective (q b a) := by
  intro x
  obtain ⟨y,hy⟩ := (homogeneousSectionsEquiv (linear b a) Nat.one_pos).surjective x
  obtain ⟨r,hr⟩ := dehom_surjective _ (linear b a) y
  refine ⟨forward b r,?_⟩
  rw [q_linearChart,cancel]
  exact (congrArg (homogeneousSectionsEquiv (linear b a) Nat.one_pos) hr).trans hy

theorem q_self (a : BlockIndex k m) : q b a (X a) = 1 := by
  rw [q,Degeneracy.normalize,RingHom.comp_apply,RingHom.comp_apply,
    dehom_self _ (isHomogeneous_X ℂ a),map_one,map_one]

/-- The only relation in the normalized chart is that the denominator is one. -/
theorem q_ker (a : BlockIndex k m) :
    RingHom.ker (q b a) = Ideal.span {X a - 1} := by
  rw [← DegreeOneChart.ker_dehom (grading k m) (isHomogeneous_X ℂ a)]
  let g := ((ambientIso b).inv.app (chart a).1).hom
  let h := (Proj.basicOpenIsoAway (grading k m) (X a) (isHomogeneous_X ℂ a)
    Nat.one_pos).commRingCatIsoToRingEquiv
  have hg : Function.Injective g :=
    (asIso ((ambientIso b).inv.app (chart a).1)).commRingCatIsoToRingEquiv.injective
  have he : (Proj.awayToSection (grading k m) (X a)).hom = h.toRingHom := by
    rw [← Proj.basicOpenIsoAway_hom (grading k m) (X a) (isHomogeneous_X ℂ a) Nat.one_pos]
    rfl
  ext r
  simp only [RingHom.mem_ker,q,Degeneracy.normalize,RingHom.comp_apply,he]
  exact (map_eq_zero_iff _ hg).trans (map_eq_zero_iff _ h.injective)

theorem q_C (a : BlockIndex k m) (c : ℂ) :
    q b a (C c) = AffineSmoothness.coefficientMap (ambientProjection (n+1)) (pull b a) c := by
  have h : backward b (C c) = C c := (polynomialBasisEquiv b).symm.commutes c
  rw [q_linearChart,h]
  refine Eq.trans ?_ (homogeneous_coefficientMap_eq_constant Nat.one_pos (linear b a) c).symm
  rw [linearChart,RingHom.comp_apply,dehom_of_mem _ _ (isHomogeneous_C _ c)]
  rfl

theorem bracket_C (τ : AlgebraicBivector (ambientProjection (n+1)))
    (a : BlockIndex k m) (c : ℂ) (g : Γ(ProjectiveAmbient (n+1), pull b a)) :
    (algebraicBivectorBracket _ τ).bracket (pull b a) (q b a (C c)) g = 0 := by
  rw [q_C]
  change (algebraicBivectorBiderivation _ τ).bracket _ _ _ = _
  rw [(algebraicBivectorBiderivation _ τ).skew,algebraicBivectorBiderivation_isRelative,neg_zero]

theorem backward_bracket (f : Potentials k m) (hP : HasBlockTrivector P b)
    (hsum : polynomialInBasis F b = ∑ t, part f t) (u v : Poly k m) :
    backward b (blockBracket f u v) =
      bracketFromCoefficients (contractionCoefficients F P) (backward b u) (backward b v) := by
  apply (polynomialBasisEquiv b).injective
  have h := normalForm_bracket_covariance F P b f hP hsum (backward b u) (backward b v)
  change forward b _ = blockBracket f (forward b _) (forward b _) at h
  rw [cancel',cancel'] at h
  exact (cancel' b _).trans h.symm

/-- In adapted coordinates the ambient bivector evaluated on the two actual
ratio sections is the degree-three numerator divided by the chart coordinate
cubed. No smoothness or Jacobi hypothesis is used. -/
theorem bracket_X (f : Potentials k m) (hP : HasBlockTrivector P b)
    (hsum : polynomialInBasis F b = ∑ t, part f t)
    (τ : AlgebraicBivector (ambientProjection (n+1)))
    (hτ : algebraicBivectorBracket _ τ = contractionProjectiveBracket F P hF)
    (a i j : BlockIndex k m) :
    (algebraicBivectorBracket _ τ).bracket (pull b a) (q b a (X i)) (q b a (X j)) =
      q b a (X a * blockBracket f (X i) (X j) - X i * blockBracket f (X a) (X j) +
        X j * blockBracket f (X a) (X i)) := by
  rw [hτ,q_linearChart,q_linearChart,q_linearChart,map_add,map_sub,map_mul,map_mul,map_mul,
    backward_bracket F P b f hP hsum,backward_bracket F P b f hP hsum,
    backward_bracket F P b f hP hsum]
  exact linearChart_bracket _ (contractionCoefficients_isHomogeneous F P hF)
    (contraction_skew F P) (linear b a) (linear b i) (linear b j)

end NcCubic.Paper.BondalRatio
