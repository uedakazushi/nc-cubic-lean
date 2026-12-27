/- The projective unit locus is the complement of the individual
homogeneous divisors. On this locus the logarithmic expression equals
the restriction of the global section in every Serre frame. -/
module
public import NcCubic.PaperLogSectionsDLogLocus
public import NcCubic.PaperLogSectionsGlue

@[expose] public noncomputable section
namespace NcCubic.Paper.Log.Sections.Atlas
open AlgebraicGeometry CategoryTheory Opposite LowTwist
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A σ ι : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (Z : Atlas 𝒜 ι) (a : ι)
    (f : AlgebraicGeometry.Proj 𝒜 ⟶ Spec (CommRingCat.of ℂ))
    {p : ℕ} (t : ℕ) (d : Fin (p+1) → ℕ) (q : ∀ i, 𝒜 (d i))

abbrev arguments (i : Fin (p+1)) : Z.R a := Z.read a (q i)

theorem locus_iff (P : AlgebraicGeometry.Proj 𝒜) :
    P ∈ Locus.domain (Z.arguments a d q) ↔
      P ∈ Z.U a ∧ ∀ i, P ∈ Proj.basicOpen 𝒜 (q i).val := by
  rw [Locus.domain_mem]
  refine and_congr_right fun h => forall_congr' fun i => ?_
  have he : (AlgebraicGeometry.Proj 𝒜).basicOpen (Z.arguments a d q i) =
      Z.U a ⊓ Proj.basicOpen 𝒜 (q i).val :=
    Stacks.ProjChartBasicOpen.basicOpen_awayToSection_mk _ _ Nat.one_pos _ _ _
  rw [he]
  exact and_iff_right h

def Logarithmic (c : ℕ) (w : Fin (p+1) → ℕ) (β : Γ(bundle f p t,⊤)) : Prop :=
  ∀ b : ι,
    let y := Z.arguments b d q
    let V := Locus.domain y
    let z := Locus.coordinate y
    let u := Locus.inverse y
    (∀ P, P ∈ V ↔ P ∈ Z.U b ∧ ∀ i, P ∈ Proj.basicOpen 𝒜 (q i).val) ∧
    (∀ i, Sections.ratio w z u i * ratioInv w z u i = 1) ∧
    restrict (bundle f p t) (show V ≤ ⊤ from le_top) β =
      tmul _ _ (((c : Γ(AlgebraicGeometry.Proj 𝒜,V)) * ∏ i, z i) •
        logWedge f (Sections.ratio w z u) (ratioInv w z u)) (Z.frame b t (Locus.below y))

theorem logarithmic (c : ℕ) (w : Fin (p+1) → ℕ)
    (hd : ∀ i, d i = c * w i) (hw : w 0 = 1)
    {β : Γ(bundle f p t,⊤)} (hβ : Z.Represents f t d q β) :
    Z.Logarithmic f t d q c w β := by
  intro b
  let y := Z.arguments b d q
  refine ⟨Z.locus_iff b d q,ratio_mul_inv w _ _ (Locus.mul_inverse y),?_⟩
  have he : restrict (bundle f p t) (show Locus.domain y ≤ ⊤ from le_top) β =
      restrict (bundle f p t) (Locus.below y)
        (restrict (bundle f p t) (show Z.U b ≤ ⊤ from le_top) β) := by
    unfold restrict
    rw [← (bundle f p t).presheaf.map_comp_apply]
    rfl
  rw [he,hβ b,piece,tmul_res,coefficient,Locus.local_log f y (Z.affine b) d w c hd hw,
    generator_restrict]

end NcCubic.Paper.Log.Sections.Atlas
