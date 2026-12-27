/- The two projective spaces and the two hypersurfaces in
standard coordinates and in block coordinates. -/
module
public import NcCubic.PaperFibresOver
public import NcCubic.PaperFibresDomains
public import StacksFrontier.AlgebraicGeometry.Blowup.RelativeProj

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted.Coordinates
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
open Stacks.HomogeneousIdeal (quotientGrading quotientMk mk_mem_quotientGrading)
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)
open Geometry.CanonicalHypersurface (embedding equationIdeal)
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {k m N n : ℕ}
variable (b : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N))

abbrev standard (N : ℕ) := AlgebraicGeometry.Proj (homogeneousSubmodule (Fin N) ℂ)

def forward : homogeneousSubmodule (Fin N) ℂ →+*ᵍ homogeneousSubmodule (BlockIndex k m) ℂ where
  toRingHom := (polynomialBasisEquiv b).toRingEquiv.toRingHom
  map_mem h := BlockHessian.homogeneous_in_basis h b

def backward : homogeneousSubmodule (BlockIndex k m) ℂ →+*ᵍ homogeneousSubmodule (Fin N) ℂ where
  toRingHom := (polynomialBasisEquiv b).symm.toRingEquiv.toRingHom
  map_mem {d} {D} h := by
    change D.IsHomogeneous d at h
    change (polynomialFromBasis b D).IsHomogeneous d
    unfold polynomialFromBasis
    simpa only [one_mul] using h.aeval (fun j => ∑ i : Fin N, C (b.repr (Pi.single i 1) j) * X i)
      (fun _ => IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _)

theorem cancel (P : CubicPolynomial N) : backward b (forward b P) = P :=
  (polynomialBasisEquiv b).symm_apply_apply P

theorem cancel' (P : Poly k m) : forward b (backward b P) = P :=
  (polynomialBasisEquiv b).apply_symm_apply P

theorem onto_forward : Function.Surjective (forward b) :=
  fun P => ⟨backward b P,cancel' b P⟩
theorem onto_backward : Function.Surjective (backward b) :=
  fun P => ⟨forward b P,cancel b P⟩

def ambientIso : ambient k m ≅ standard N where
  hom := Proj.map (forward b) (Proj.irrelevant_le_map_of_surjective _ (onto_forward b))
  inv := Proj.map (backward b) (Proj.irrelevant_le_map_of_surjective _ (onto_backward b))
  hom_inv_id := by
    rw [← Proj.map_comp]
    refine (Proj.map_congr ?_ _ _).trans Proj.map_id
    exact GradedRingHom.ext (cancel' b)
  inv_hom_id := by
    rw [← Proj.map_comp]
    refine (Proj.map_congr ?_ _ _).trans Proj.map_id
    exact GradedRingHom.ext (cancel b)

variable (c : Module.Basis (BlockIndex k m) ℂ (CoordinateSpace (n+1)))

theorem ambientIso_over :
    (ambientIso c).hom ≫ projToSpecCoeff ℂ n = ambientToCoeff k m := by
  let a := (GradedRing.projZeroRingHom' (polyGrading ℂ n)).comp
    (algebraMap ℂ (MvPolynomial (Fin (n+1)) ℂ))
  have ha (r : ℂ) : (a r).val = C r :=
    Stacks.AlgebraicGeometry.RelativeProj.projZeroRingHom'_coe_of_mem (polyGrading ℂ n)
      (isHomogeneous_C _ r)
  let h := Stacks.AlgebraicGeometry.ProjShared.mapDomain_eq_top_of_surjective
    _ _ _ (onto_forward c)
  have e : Stacks.AlgebraicGeometry.RelativeProj.mapHomOfTop _ _ (forward c) h =
      (ambientIso c).hom :=
    Stacks.AlgebraicGeometry.RelativeProj.mapHomOfTop_eq_map _ _ _ _ _
  rw [← e]
  refine everywhere_over (forward c) a (ambientConstants k m) ?_ h
  intro r
  rw [ha]
  exact (polynomialBasisEquiv c).commutes r

end NcCubic.Paper.Fibres.Weighted.Coordinates
