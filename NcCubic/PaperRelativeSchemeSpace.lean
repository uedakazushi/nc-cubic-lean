/- Comparison with the affine-pair topology used for the rank
strata. -/
module
public import NcCubic.PaperRelativeSchemeStable
public import NcCubic.PaperRelativeQuotient

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeScheme
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeAction Family
open PrimeSpectrum
variable {N : ℕ} (hN : 0 < N)

def ambient (N : ℕ) : PrimeSpectrum (PairRing N) → Relative.Space N :=
  comap (Ideal.Quotient.mk (Relative.equations N))

theorem ambient_range (N : ℕ) : Set.range (ambient N) =
    zeroLocus (Relative.equations N : Set (Relative.Ambient N)) := by
  rw [ambient,range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]

theorem ambient_embedding (N : ℕ) : Topology.IsEmbedding (ambient N) :=
  isEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective

theorem ambient_smooth (y : PrimeSpectrum (PairRing N)) :
    ambient N y ∈ Relative.smooth N ↔ y ∈ pairOpen hN := Iff.rfl

def image (hN : 0 < N) : (Total hN).left → Relative.total N :=
  fun y => ⟨ambient N y.val,(ambient_smooth hN y.val).mpr y.property,
    (ambient_range N) ▸ (Set.mem_range_self y.val)⟩

theorem image_surjective : Function.Surjective (image hN) := by
  rintro ⟨z,hz,he⟩
  obtain ⟨y,rfl⟩ := (show z ∈ Set.range (ambient N) from (ambient_range N).symm ▸ he)
  exact ⟨⟨y,(ambient_smooth hN y).mp hz⟩,rfl⟩

theorem image_embedding : Topology.IsEmbedding (image hN) :=
  (ambient_embedding N).restrict
    (show Set.MapsTo (ambient N) (pairOpen hN).1 (Relative.total N) from
      fun y hy => (image hN ⟨y,hy⟩).property)

def space (hN : 0 < N) : (Total hN).left ≃ₜ Relative.total N :=
  (image_embedding hN).toHomeomorphOfSurjective (image_surjective hN)

theorem space_apply (y : (Total hN).left) :
    (space hN y).val = ambient N y.val := rfl

end NcCubic.Paper.RelativeScheme
