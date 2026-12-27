/- Map from fixed stack components to relative components by generic
rank. Its value is characterized by density, and it is surjective.
The underlying map of points is injective onto the full fibre. -/
module
public import NcCubic.PaperFixedPointMap
public import NcCubic.PaperFermatLength
public import NcCubic.PaperFermatStratum
public import NcCubic.PaperFermatStack

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open AlgebraicGeometry CategoryTheory Symmetry
open RelativePGL RelativeFibre StackQuotient
open JacobiEquations (parametersEquiv)
attribute [local instance] MvPolynomial.gradedAlgebra Suitable.pointTopology
set_option maxHeartbeats 670000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (hn : 3 ≤ n) (ρ : Partition (n+2))
open RelativeFibre.Projective
variable {C : BigFppfSite.{0}} (s : Supports C (Nat.succ_pos (n+1)))
  (t : Sites C (Nat.succ_pos (n+1)))
local notation "H" => t.fixed (equation (n+2))

include hn in
/-- A single map of points comparing the three component classifications.
The index of the relative stratum meeting a dense subset is exactly
one less than the number of parts (indices start at zero). -/
def Comparison : Prop :=
  ∃ (j : (H).points → s.pair.points) (e : Shapes (n+2) ≃ irreducibleComponents (H).points),
    Continuous j ∧ Function.Injective j ∧
    Set.range j = forgetPoints s ⁻¹' {cubicPoint s (equation (n+2))} ∧
    (∀ x : PrimeSpectrum (Fixed (n+2)), j ((H).atlas x) = onPairs s x) ∧
    (∀ τ, (e (shape τ)).val = (H).atlas '' locus (by omega) τ) ∧
    (∀ p i, closure ((e p).val ∩ j ⁻¹' s.stackStratum i) = (e p).val ↔
      i = lengthIndex (Nat.succ_pos (n+1)) p) ∧
    (∀ p, j '' (e p).val ⊆
      (s.stackComponents (by omega) (lengthIndex (Nat.succ_pos (n+1)) p)).val) ∧
    Function.Surjective ((s.stackComponents (by omega)) ∘
      lengthIndex (Nat.succ_pos (n+1)) ∘ e.symm)

theorem comparison : Comparison hn s t := by
  let hN := Nat.succ_pos (n+1)
  obtain ⟨j,hj,hi,hf,he⟩ := exists_fibre_map (equation (n+2)) s t
  obtain ⟨_,_,_,_,_,hq⟩ := fermatStack n hn
  obtain ⟨_,_,_,_,⟨e,_,hshape,_⟩,_⟩ := hq C H
  have hd (p : Shapes (n+2)) (i : Relative.Index (n+2)) :
      closure ((e p).val ∩ j ⁻¹' s.stackStratum i) = (e p).val ↔ i = lengthIndex hN p := by
    obtain ⟨τ,rfl⟩ := shape_surjective (n+2) p
    rw [hshape]
    refine (dense_stratum_iff hn τ s H j hj he i).trans ?_
    have hc : Relative.count (lengthIndex hN (shape τ)) = count τ :=
      (length_count hN (shape τ)).trans (size_count τ)
    rw [← hc]
    exact ⟨fun h => Fin.ext (Nat.succ.inj h.symm),fun h => congrArg Relative.count h.symm⟩
  refine ⟨j,e,hj,hi,hf,he,hshape,hd,?_,(s.stackComponents (by omega)).surjective.comp
    ((length_surjective hN).comp e.symm.surjective)⟩
  intro p
  let i := lengthIndex hN p
  rw [← (s.stratum (by omega) i).2.2.2,← (hd p i).mpr rfl]
  exact (image_closure_subset_closure_image hj).trans
    (closure_mono (Set.image_subset_iff.mpr Set.inter_subset_right))

end NcCubic.Paper.Fermat
