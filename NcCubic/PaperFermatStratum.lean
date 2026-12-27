/- Dense intersections of a fixed component with relative strata.
A locally closed set can be tested on any dense set of complex
points when all those points either lie in it or avoid it. -/
module
public import NcCubic.PaperFermatProjection
public import NcCubic.PaperFixedPoints

@[expose] public noncomputable section
namespace NcCubic.Paper.Fermat
open AlgebraicGeometry CategoryTheory Symmetry
open RelativePGL RelativeFibre StackQuotient
open JacobiEquations (parametersEquiv)
attribute [local instance] MvPolynomial.gradedAlgebra Suitable.pointTopology
set_option maxHeartbeats 670000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (hn : 3 ≤ n) (ρ : Partition (n+2))

private theorem dense_iff {X Y : Type*} [TopologicalSpace Y] (f : X → Y) (A : Set X)
    (Z T : Set Y) (P : Prop) (hn : Z.Nonempty) (hc : IsClosed Z)
    (hd : closure (f '' A) = Z) (hl : IsLocallyClosed T) (hi : ∀ x ∈ A, f x ∈ T ↔ P) :
    closure (Z ∩ T) = Z ↔ P := by
  have hZ : f '' A ⊆ Z := hd ▸ subset_closure
  constructor
  · intro h
    obtain ⟨U,B,ho,hb,rfl⟩ := hl
    have hsb : Z ⊆ B := by
      calc
        Z = closure (Z ∩ (U ∩ B)) := h.symm
        _ ⊆ B := closure_minimal (fun _ hz => hz.2.2) hb
    have hne : (Z ∩ (U ∩ B)).Nonempty := by
      by_contra! h0
      rw [h0,closure_empty] at h
      exact hn.ne_empty h.symm
    obtain ⟨y,hy,hy',_⟩ := hne
    obtain ⟨z,hz,x,hx,hxz⟩ := mem_closure_iff.mp (hd.symm ▸ hy : y ∈ closure (f '' A)) U ho hy'
    apply (hi x hx).mp
    exact ⟨hxz.symm ▸ hz,hsb (hZ (Set.mem_image_of_mem f hx))⟩
  · intro h
    refine Set.Subset.antisymm (closure_minimal Set.inter_subset_left hc) ?_
    calc
      Z = closure (f '' A) := hd.symm
      _ ⊆ closure (Z ∩ T) := closure_mono (fun _ hz => ⟨hZ hz, by
        obtain ⟨x,hx,rfl⟩ := hz
        exact (hi x hx).mpr h⟩)

variable {C : BigFppfSite.{0}} (s : Supports C (Nat.succ_pos (n+1)))
  (H : Suitable C (ProjectiveAut.presentation (equation (n+2)) (Nat.succ_pos (n+1))))
  (j : H.points → s.pair.points)

include hn in
theorem dense_stratum_iff (hj : Continuous j)
    (he : ∀ x, j (H.atlas x) = onPairs s x) (i : Relative.Index (n+2)) :
    let Z := H.atlas '' locus (by omega) ρ
    closure (Z ∩ j ⁻¹' s.stackStratum i) = Z ↔ count ρ = Relative.count i := by
  let h : 5 ≤ n+2 := by omega
  let e := ProjectiveAut.stackComponents (equation (n+2)) H
  have hZ : H.atlas '' locus h ρ ∈ irreducibleComponents H.points :=
    (e ⟦componentEquiv h ρ⟧).property
  let A := {x | complexPoint x ∈ bigCell h ρ}
  have hd : closure ((H.atlas ∘ complexPoint) '' A) = H.atlas '' locus h ρ := by
    rw [Set.image_comp,← closure_image_closure
      (ProjectiveAut.stackChart (equation (n+2)) H).continuous]
    change closure (H.atlas '' closure (complexPoint '' {x | complexPoint x ∈ bigCell h ρ})) = _
    rw [dense_complex,(isClosed_of_mem_irreducibleComponents _ hZ).closure_eq]
  apply dense_iff (H.atlas ∘ complexPoint) A _ _ _ hZ.1.1
    (isClosed_of_mem_irreducibleComponents _ hZ) hd
    ((s.stratum (by omega) i).1.preimage hj)
  intro x hx
  rw [Set.mem_preimage,Function.comp_apply,he]
  exact projection_stratum_iff hn ρ s x hx i

end NcCubic.Paper.Fermat
