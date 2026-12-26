/- Orbit charts lying over a fixed open of the target. The finite
subcover only needs the parameter scheme to be Noetherian. -/
module
public import NcCubic.PaperHomogeneousParameter
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous.Family
open AlgebraicGeometry CategoryTheory Geometry TopologicalSpace
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)} {g : Y ⟶ Spec (CommRingCat.of ℂ)}
variable (F : Family g f) (x : Point f ℂ) (U : X.Opens)

def Good (W : Y.affineOpens) : Prop :=
  letI : Algebra ℂ Γ(Y,W.val) := (AffineSmoothness.coefficientMap g W.val).toAlgebra
  (F.orbit x (Point.universal g W)).In U

def preimage (W : Y.affineOpens) : Y.Opens :=
  letI : Algebra ℂ Γ(Y,W.val) := (AffineSmoothness.coefficientMap g W.val).toAlgebra
  W.property.fromSpec ''ᵁ ((F.orbit x (Point.universal g W)).hom ⁻¹ᵁ U)

theorem preimage_le (W : Y.affineOpens) : F.preimage x U W ≤ W.val := by
  intro y hy
  obtain ⟨z,-,rfl⟩ := hy
  exact Point.universal_in g W (TopologicalSpace.Opens.mem_top z)

theorem preimage_iff (W : Y.affineOpens) {B : Type} [CommRing B] [Algebra ℂ B]
    (t : Point g B) (ht : t.In W.val) :
    t.In (F.preimage x U W) ↔ (F.orbit x t).In U := by
  let : Algebra ℂ Γ(Y,W.val) := (AffineSmoothness.coefficientMap g W.val).toAlgebra
  let q := Point.universal g W
  let e := t.algValue W.val ht
  have he : q.map e = t := t.map_universal W ht
  conv_lhs => rw [← he]
  conv_rhs => rw [← he,← F.orbit_map]
  change (⊤ : (Spec (CommRingCat.of B)).Opens) ≤
    (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ W.property.fromSpec) ⁻¹ᵁ
      (W.property.fromSpec ''ᵁ ((F.orbit x q).hom ⁻¹ᵁ U)) ↔ _
  rw [Scheme.Hom.comp_preimage,W.property.fromSpec.preimage_image_eq]
  rfl

theorem chart (t : Point g ℂ) (ht : (F.orbit x t).In U) :
    ∃ W : Y.affineOpens, F.Good x U W ∧ t.In W.val := by
  obtain ⟨W,hW⟩ := t.affine_neighborhood
  have hm := (F.preimage_iff x U W t hW).mpr ht
  let z : PrimeSpectrum ℂ := Classical.arbitrary _
  obtain ⟨_,⟨V,hV,rfl⟩,hv,hsub⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (hm (TopologicalSpace.Opens.mem_top z)) (F.preimage x U W).isOpen
  let V' : Y.affineOpens := ⟨V,hV⟩
  let : Algebra ℂ Γ(Y,V'.val) := (AffineSmoothness.coefficientMap g V'.val).toAlgebra
  have hu : (Point.universal g V').In (F.preimage x U W) :=
    (Point.universal_in g V').mono hsub
  refine ⟨V',(F.preimage_iff x U W _ (hu.mono (F.preimage_le x U W))).mp hu,?_⟩
  intro w _
  rw [Subsingleton.elim w z]
  exact hv

theorem finite_charts [NoetherianSpace Y] :
    ∃ s : Finset {W : Y.affineOpens // F.Good x U W},
    ∀ t : Point g ℂ, (F.orbit x t).In U → ∃ W ∈ s, t.In W.val.val := by
  let V := {W : Y.affineOpens // F.Good x U W}
  let T : V → Set Y := fun W => W.val.val
  have h := NoetherianSpace.isCompact (⋃ i, T i)
  obtain ⟨s,hs⟩ := h.elim_finite_subcover T (fun W => W.val.val.isOpen) Set.Subset.rfl
  refine ⟨s,?_⟩
  intro t ht
  obtain ⟨W,hW,hw⟩ := F.chart x U t ht
  let z : PrimeSpectrum ℂ := Classical.arbitrary _
  have hz : t.hom z ∈ ⋃ i, T i :=
    Set.mem_iUnion.mpr ⟨⟨W,hW⟩,hw (TopologicalSpace.Opens.mem_top z)⟩
  obtain ⟨w,hsw,hm⟩ := Set.mem_iUnion₂.mp (hs hz)
  refine ⟨w,hsw,?_⟩
  intro a _
  rw [Subsingleton.elim a z]
  exact hm

end NcCubic.Paper.Homogeneous.Family
