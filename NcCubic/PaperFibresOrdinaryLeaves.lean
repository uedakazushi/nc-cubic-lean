/- The maximal-rank part of the fibre in ordinary projective
coordinates. The dense open and the connected-component description
are transported through the same change of grading. -/
module
public import NcCubic.PaperFibresOrdinaryRestricted

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

variable {k n : ℕ} {F : Poly (k+1) 0} {f : Potentials (k+1) 0}
    (hf : ∀ s, (f s).IsHomogeneous 3)

open Integrals Module

def ordinaryFibre (F : Poly (k+1) 0) (f : Potentials (k+1) 0)
    (hf : ∀ s, (f s).IsHomogeneous 3) (b : Projectivization ℂ (Values k 0)) :
    Set (Integrals.Point (k+1) 0) :=
  {p | eval p.rep F = 0 ∧
    (projectiveMap (truncated f) (weight_truncated hf) p).map (ordinaryEquiv k) = some b ∧
    finrank ℂ (restrictedSharp F p.rep).range = 2*(k+1)}

theorem ordinary_fibre_eq (b : WeightedSpace k 0) :
    ordinaryFibre F f hf (ordinaryEquiv k b) = cubicFibre F f hf b := by
  ext p
  simp only [ordinaryFibre,cubicFibre,Set.mem_ofPred_eq]
  rw [← Option.map_some,Option.map_inj_right (f := ordinaryEquiv k)
    (fun _ _ e => (ordinaryEquiv k).injective e)]

variable {hsum : F = ∑ s, part f s}

theorem ordinary_leaf (hl : Leaves n hsum hf)
    (b : Projectivization ℂ (Values k 0)) (p : Integrals.Point (k+1) 0)
    (hp : p ∈ ordinaryFibre F f hf b) :
    CubicLeaf hsum (connectedComponentIn (ordinaryFibre F f hf b) p) := by
  obtain ⟨z,rfl⟩ := (ordinaryEquiv k).surjective b
  rw [ordinary_fibre_eq] at hp ⊢
  exact hl.cubic _ _ hp

def OrdinaryGeneral (hsum : F = ∑ s, part f s) (hf : ∀ s, (f s).IsHomogeneous 3) : Prop :=
  ∃ U : (ordinaryScheme k).Opens, Dense (U : Set (ordinaryScheme k)) ∧
    ∀ b, (ordinaryClosedEquiv k b).val ∈ U → (ordinaryFibre F f hf b).Nonempty ∧
      ∃ (x : Space (k+1) 0) (hx : x ≠ 0), eval x F = 0 ∧ RegularAt F x ∧
        let p := Projectivization.mk ℂ x hx
        p ∈ ordinaryFibre F f hf b ∧
          CubicLeaf hsum (connectedComponentIn (ordinaryFibre F f hf b) p)

theorem ordinary_general (hu : OnOpen (Dominant.Restricted hsum hf)) :
    OrdinaryGeneral hsum hf := by
  obtain ⟨U,hU,hz⟩ := hu
  let e := Scheme.homeoOfIso (ordinaryIso k)
  refine ⟨(ordinaryIso k).inv ⁻¹ᵁ U,hU.preimage e.symm.isOpenMap,?_⟩
  intro b hb
  obtain ⟨z,rfl⟩ := (ordinaryEquiv k).surjective b
  rw [ordinaryClosed_commutes] at hb
  change e.symm (e (closedEquiv k 0 z).val) ∈ U at hb
  rw [e.symm_apply_apply] at hb
  rw [ordinary_fibre_eq]
  exact hz z hb

end NcCubic.Paper.Fibres.Weighted
