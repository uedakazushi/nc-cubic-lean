/- The dominant maps in the original coordinates, with a comparison
at every complex point of the two sources. -/
module
public import NcCubic.PaperFibresCoordinatePoint
public import NcCubic.PaperFibresTransport
public import NcCubic.Geometry.HypersurfaceSection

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
open Integrals
local notation "𝔹" => Spec (CommRingCat.of ℂ)

variable {Z : Scheme} (ι : Z ⟶ standard (n+2))
    {F : CubicPolynomial (n+2)} (hF : F.IsHomogeneous 3)
    (b : Module.Basis (BlockIndex (k+1) m) ℂ (CoordinateSpace (n+2)))
    {f : Potentials (k+1) m} (hf : ∀ s, (f s).IsHomogeneous 3)
    (hsum : polynomialInBasis F b = ∑ s, part f s)

structure Diagram (a : (standard (n+2)).PartialMap (scheme (k+1) m))
    (q : Z.PartialMap (scheme k m)) : Prop where
  dominant : a.toRationalMap.IsDominant ∧ q.toRationalMap.IsDominant
  over :
    let _ : (standard (n+2)).Over 𝔹 := ⟨projToSpecCoeff ℂ (n+1)⟩
    let _ : Z.Over 𝔹 :=
      ⟨ι ≫ projToSpecCoeff ℂ (n+1)⟩
    let _ : (scheme (k+1) m).Over 𝔹 := ⟨toCoeff (k+1) m⟩
    let _ : (scheme k m).Over 𝔹 := ⟨toCoeff k m⟩
    a.toRationalMap.IsOver 𝔹 ∧ q.toRationalMap.IsOver 𝔹
  ambientValues : ∀ x (hx : x ≠ 0) (z : WeightedSpace (k+1) m),
    let v := atVector (b.equivFun.symm x) (b.equivFun.symm.map_ne_zero_iff.mpr hx)
    projectiveMap (system f) (weight_system hf) (Projectivization.mk ℂ x hx) = some z ↔
      ∃ hd : v ∈ a.domain, a.hom ⟨v,hd⟩ = (closedEquiv (k+1) m z).val
  cubicValues : ∀ x (hx : x ≠ 0), eval (b.equivFun.symm x) F = 0 →
    ∃ u : Z,
      ι u = atVector (b.equivFun.symm x) (b.equivFun.symm.map_ne_zero_iff.mpr hx) ∧
      ∀ z : WeightedSpace k m,
        projectiveMap (truncated f) (weight_truncated hf) (Projectivization.mk ℂ x hx) = some z ↔
          ∃ hd : u ∈ q.domain, q.hom ⟨u,hd⟩ = (closedEquiv k m z).val
  bases : topologicalKrullDim (scheme (k+1) m) = ↑(m+k) ∧
    topologicalKrullDim (scheme k m) = ↑(n-2*(k+1))
  ambientLeaves : OnOpen (Dominant.Ambient (polynomialInBasis F b) f hf)
  cubicLeaves : OnOpen (Dominant.Restricted hsum hf)
  allLeaves : Leaves n hsum hf

variable [IsClosedImmersion ι] (hideal : ProjectiveSpectrum.Proj.idealOfClosedSubscheme
    (homogeneousSubmodule (Fin (n+2)) ℂ) ι = Ideal.span {F})

include hideal in
theorem input_iso :
    ∃ v : Geometry.CanonicalHypersurface.scheme F hF ≅ Z, v.hom ≫ ι = embedding F hF := by
  let G : polyGrading ℂ (n+1) 3 := ⟨F,hF⟩
  have hg := Geometry.CanonicalHypersurface.idealOfClosedSubscheme_embedding F hF 0 1
    Fin.zero_ne_one
  have h : ι.ker = (embedding F hF).ker :=
    (Geometry.HypersurfaceSection.ker_eq_zeroScheme ι G hideal).trans
      (Geometry.HypersurfaceSection.ker_eq_zeroScheme (embedding F hF) G hg).symm
  have := IsClosedImmersion.isIso_lift ι (embedding F hF) h
  exact ⟨asIso (IsClosedImmersion.lift ι (embedding F hF) h.le),IsClosedImmersion.lift_fac ι (embedding F hF) h.le⟩

include hF hideal in
theorem diagram (hN : 5 ≤ n+2) (he : n+2 = 3*(k+1)+m) (hne : F ≠ 0)
    [hs : Smooth (ι ≫ projToSpecCoeff ℂ (n+1))]
    (P : Trivector (n+2)) (hP : HasBlockTrivector P b) :
    ∃ a q, Diagram ι b hf hsum a q := by
  obtain ⟨v,hv⟩ := input_iso ι hF hideal
  have hs' : Smooth (embedding F hF ≫ projToSpecCoeff ℂ (n+1)) := by
    rw [← hv,Category.assoc]
    infer_instance
  obtain ⟨hG,hp,hi,ha,hq,da,dq,_,_,ua,uq,hl⟩ :=
    rational_maps n k m hN he F hF hne hs' P b f hf hP hsum
  let A := total hf hG hp hi
  let Q := restricted hf hG hp hi
  let e := ambientIso b
  let d := cubicIso b F hF ≪≫ v
  refine ⟨transport e A,transport d Q,
    ⟨transport_dominant e A ha,transport_dominant d Q hq⟩,?_,?_,?_,⟨da,dq⟩,ua,uq,hl⟩
  · intro _ _ _ _
    refine ⟨transport_over e A _ _ ?_,transport_over d Q _ _ ?_⟩
    · rw [show e.hom ≫ projToSpecCoeff ℂ (n+1) = _ from ambientIso_over b]
      exact integralMap_over (system f) (weight_system hf)
    · have hd : d.hom ≫ ι ≫ projToSpecCoeff ℂ (n+1) = cubicToCoeff (polynomialInBasis F b) := by
        rw [show d.hom = (cubicIso b F hF).hom ≫ v.hom from rfl,Category.assoc,
          ← Category.assoc v.hom,hv,cubicIso_over]
      rw [hd]
      exact cubicMap_over _ hf
  · intro x hx z
    dsimp only
    rw [← coordinate_point b x hx]
    exact (represents _ _ x hx z).trans (transport_value e A _ _).symm
  · intro x hx hz
    obtain ⟨u,hu,hw⟩ := cubic_atVector b hF x hx hz
    refine ⟨d.hom u,?_,fun z =>
      (cubic_realizes hf hu z).trans (transport_value d Q u _).symm⟩
    rw [show d.hom = (cubicIso b F hF).hom ≫ v.hom from rfl,← Scheme.Hom.comp_apply,
      Category.assoc,hv,Scheme.Hom.comp_apply,hw]

end NcCubic.Paper.Fibres.Weighted.Coordinates
