/- The equivalence on all test rings, expressed on the coordinate
ring of the reduced component itself, with exterior addition as inverse. -/
module
public import NcCubic.PaperFermatRank
public import NcCubic.PaperFermatProduct

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open JacobiRestriction JacobiEquations Geometry
variable {N : ℕ} (hN : 5 ≤ N) (ρ : Partition N)
  {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

abbrev Reduced := Fixed N ⧸ component hN ρ
abbrev reduce := Ideal.Quotient.mkₐ ℂ (component hN ρ)
def project (B : Part ρ) : Grassmann ρ B →ₐ[ℂ] Reduced hN ρ :=
  (reducedComponent hN ρ).symm.toAlgHom.comp (projection ρ B)

def asProduct : (Reduced hN ρ →ₐ[ℂ] R) ≃ (∀ B, Grassmann ρ B →ₐ[ℂ] R) where
  toFun y B := y.comp (project hN ρ B)
  invFun x := (sumMap ρ x).comp (reducedComponent hN ρ).toAlgHom
  left_inv y := by
    change (sumMap ρ (fun B =>
      (y.comp (reducedComponent hN ρ).symm.toAlgHom).comp (projection ρ B))).comp _ = _
    rw [projection_sumMap]
    ext x
    exact congrArg y ((reducedComponent hN ρ).symm_apply_apply x)
  right_inv x := by
    funext B
    ext p
    change sumMap ρ x ((reducedComponent hN ρ)
      ((reducedComponent hN ρ).symm (projection ρ B p))) = _
    rw [AlgEquiv.apply_symm_apply]
    exact DFunLike.congr_fun (sumMap_projection ρ B x) p

theorem asProduct_natural (g : R →ₐ[ℂ] S) (y : Reduced hN ρ →ₐ[ℂ] R) :
    asProduct hN ρ (g.comp y) = fun B => g.comp (asProduct hN ρ y B) := rfl

theorem asProduct_add (x : ∀ B, Grassmann ρ B →ₐ[ℂ] R) (p : Param N) :
    (asProduct hN ρ).symm x (reduce hN ρ (fixedQuotient N p)) =
      pointSum (fun B => (x B).comp (grassmannQuotient ρ B)) p := rfl

theorem realizes_all {n : ℕ} (hn : 3 ≤ n) (P : Trivector (n+2)) :
    BivectorSatisfiesJacobi (structureMap n) (realize hn P) ↔
      ∃! x : Fixed (n+2) →ₐ[ℂ] ℂ, tensor x = P := by
  constructor
  · intro hp
    let x := (parametersEquiv (n+2) ℂ ℂ).symm ((exteriorTrivectorEquiv _).symm P)
    have hx : parameter x = P := by
      unfold x
      rw [parameter,Equiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    have hj := (jacobi_geometric hn P).mp hp
    rw [← hx] at hj
    let y := Ideal.Quotient.liftₐ (poissonIdeal (n+2)) x
      (fun _ hg => (point_iff x).mpr hj hg)
    exact ⟨y,hx,fun _ he => tensor_injective (he.trans hx.symm)⟩
  · rintro ⟨x,rfl,_⟩
    exact point_poisson hn x

end NcCubic.Paper.Fermat
