/- Pfaffians detect vanishing on all the chart quotients, and hence give
the scheme-theoretic image of a bracket degeneracy locus. -/
module
public import NcCubic.PaperBondalEvaluate
public import NcCubic.PaperBondalImage

@[expose] public noncomputable section
namespace NcCubic.Paper.Bondal
open Geometry AlgebraicGeometry CategoryTheory MvPolynomial BlockRank JacobianBlocks
open Degeneracy DegreeOneChart
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k m : ℕ} {F : Poly k m} {f : Potentials k m}

def ratio (f : Potentials k m) (a i l : BlockIndex k m) : Poly k m :=
  X a * blockBracket f (X i) (X l) - X i * blockBracket f (X a) (X l) +
    X l * blockBracket f (X a) (X i)

theorem chart_pf {R : Type*} [CommRing R] (φ : Poly k m →+* R)
    (hsum : F = ∑ t, part f t) (a : BlockIndex k m) (ha : coords φ a = 1) (j : ℕ) :
    (ambientTensor φ a ha F)^j = 0 ↔
      ∀ v : Exterior.Slot j → BlockIndex k m,
        Exterior.pf (fun i l => φ (ratio f a i l)) v = 0 := by
  let : Algebra ℂ R := (φ.comp C).toAlgebra
  let L := (LinearMap.ker (chartCovector (R := R) a)).subtype
  have h : (fun i l => φ (ratio f a i l)) =
      (fun i l => evaluate (chartCovector i) (chartCovector l)
        (ExteriorAlgebra.map L (ambientTensor φ a ha F))) :=
    funext fun i => funext fun l => (ratio_bracket φ hsum a ha i l).symm
  rw [h, ← (chart_injective φ a ha).eq_iff, map_zero, map_pow]
  unfold L
  rw [chart_inclusion]
  exact Exterior.projected_raw_pow φ F _ j

theorem normalize_surjective (a : BlockIndex k m) : Function.Surjective (normalize a) := by
  intro x
  let e := (Proj.basicOpenIsoAway (grading k m) (X a) (isHomogeneous_X ℂ a)
    Nat.one_pos).commRingCatIsoToRingEquiv
  obtain ⟨y, hy⟩ := e.surjective x
  obtain ⟨z,hz⟩ := dehom_surjective (grading k m) (isHomogeneous_X ℂ a) y
  refine ⟨z,?_⟩
  rw [Degeneracy.normalize, RingHom.comp_apply, hz,
    ← Proj.basicOpenIsoAway_hom (grading k m) (X a) (isHomogeneous_X ℂ a) Nat.one_pos]
  exact hy

variable {Z S : Scheme} {g : Z ⟶ S} (r : Z ⟶ space k m) [IsClosedImmersion r]
    (π : AlgebraicBivector g)

/-- The part of the bracket table used to compute the ideal is on the
actual preimages of the adapted standard charts. -/
def RatioTable (f : Potentials k m) : Prop :=
  ∀ a : BlockIndex k m, let q := (r.app (chart a).1).hom.comp (normalize a)
    (∀ (c : ℂ) (t : Γ(Z,r ⁻¹ᵁ (chart a).1)),
      (algebraicBivectorBracket g π).bracket _ (q (C c)) t = 0) ∧
    (∀ i l, (algebraicBivectorBracket g π).bracket _ (q (X i)) (q (X l)) = q (ratio f a i l))

theorem image_formula (hF : F.IsHomogeneous 3) (hsum : F = ∑ t, part f t)
    (hπ : RatioTable r π f) (j : ℕ) :
    ((powerIdeal π j).subschemeι ≫ r).ker = r.ker ⊔ ambientIdeal hF (j+1) := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top chart Degeneracy.cover
  intro a
  obtain ⟨hc, ht⟩ := hπ a
  apply eq_of_forall_ge_iff
  intro J
  change _ ↔ r.ker.ideal (chart a) ⊔ (ambientIdeal hF (j+1)).ideal (chart a) ≤ J
  rw [power_image_le r π j (chart a) J (normalize a) (normalize_surjective a)
    hc (fun i l => normalize a (ratio f a i l)) ht, sup_le_iff,
    ambient_sheaf hF (j+1) a J, ambientZero, chart_pf _ hsum]
  rfl

end NcCubic.Paper.Bondal
