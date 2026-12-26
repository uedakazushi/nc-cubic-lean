/- Low-twist vanishing for projective complete intersections.
Here the space of sections is that of the actual tensor product of
the exterior power of the relative cotangent sheaf with the Serre
twist on Proj. -/
module

public import NcCubic.PaperVanishingDescent
public import NcCubic.PaperVanishingTrivialize
public import NcCubic.PaperVanishingAffine

@[expose] public noncomputable section
namespace NcCubic.Paper
open AlgebraicGeometry LowTwist
attribute [local instance] MvPolynomial.gradedAlgebra

def VanishingStatement : Prop :=
  ∀ (r n : ℕ) (Z : LowTwist.Variety r n), 2 ≤ n →
    ∀ (p : ℕ) (t : ℤ), 1 ≤ p → p < n → t ≤ (p : ℤ) →
    ∀ w : Γ(tensor (differentialForms Z.proj p)
      (ProjectiveSpectrum.Proj.twistingSheaf Z.grading t),⊤), w = 0

theorem vanishing : VanishingStatement := by
  intro r n Z _ p t hp hn ht
  have h := Z.twisted_zero t (differentialForms Z.proj p)
    (Z.frame_bijection t _) (fun s => Z.glued_zero t (affineComparison Z.proj p) s hp hn ht)
  have ht1 : t * ((1:ℕ) : ℤ) = t := by simp
  unfold LowTwist.Variety.twisted LowTwist.Variety.line at h
  rw [ht1] at h
  exact h

end NcCubic.Paper
