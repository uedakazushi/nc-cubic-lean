/- Dominance of both scheme maps. A dense open of each target has all
its closed points represented by maximal-rank analytic leaves. -/
module
public import NcCubic.PaperFibresDomains
public import NcCubic.PaperFibresDominant
public import Mathlib.AlgebraicGeometry.Birational.RationalMap

@[expose] public noncomputable section
namespace NcCubic.Paper.Fibres.Weighted
open AlgebraicGeometry MvPolynomial BlockRank Log CategoryTheory
attribute [local instance] MvPolynomial.weightedGradedAlgebra MvPolynomial.gradedAlgebra
set_option maxHeartbeats 600000

variable {k m n : ℕ} {F : Poly (k+1) m} {f : Potentials (k+1) m}

/-- Over every closed point of a single dense open the condition holds. -/
def OnOpen (p : WeightedSpace k m → Prop) : Prop :=
  ∃ U : (scheme k m).Opens, Dense (U : Set (scheme k m)) ∧
    ∀ z, (closedEquiv k m z).val ∈ U → p z

theorem general_image {Y : Scheme} (g : Y ⟶ scheme k m)
    {p : WeightedSpace k m → Prop} (hp : Dominant.General p)
    (hi : ∀ z, p z → (closedEquiv k m z).val ∈ Set.range g) :
    IsDominant g ∧ OnOpen p := by
  obtain ⟨d,H,_,hH,_,_,hz,hq⟩ := hp
  let U := AlgebraicGeometry.Proj.basicOpen (grading k m) H
  have hv (x : Values k m) (hx : x ≠ 0) :
      ofTuple x hx ∈ U ↔ eval x H ≠ 0 := not_congr (mem_tuple hH)
  let S : Set (scheme k m) := {v | ∃ (x : Values k m) (hx : x ≠ 0),
    eval x H ≠ 0 ∧ ofTuple x hx = v}
  have hd : Dense S := by
    obtain ⟨T,hT⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus (grading k m) _).mp
      (isClosed_closure (s := S))
    intro v
    rw [hT]
    intro a ha
    suffices a = 0 by rw [this]; exact zero_mem _
    apply hq a
    intro x hx
    obtain ⟨h0,_⟩ := hz x hx
    have he : ofTuple x h0 ∈ closure S := subset_closure ⟨x,h0,hx,rfl⟩
    rw [hT] at he
    exact Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (eval x)) (he ha)
  refine ⟨⟨hd.mono ?_⟩,U,hd.mono ?_,?_⟩
  · rintro _ ⟨x,hx,h,rfl⟩
    exact hi _ (hz x h).choose_spec
  · rintro _ ⟨x,hx,h,rfl⟩
    exact (hv x hx).mpr h
  · intro z
    induction z using point_induction with
    | h x hx =>
      intro h
      exact (hz x ((hv x hx).mp h)).choose_spec

variable (hf : ∀ s, (f s).IsHomogeneous 3) (hF : F.IsHomogeneous 3)
  (hp : Prime F) (hi : FirstIntegrals n F f hf)

def total (hF : F.IsHomogeneous 3) (hp : Prime F) (hi : FirstIntegrals n F f hf) :
    (ambient (k+1) m).PartialMap (scheme (k+1) m) :=
  ⟨_,(dense_domains hf hF hp hi).1,integralMap (system f) (weight_system hf)⟩

def restricted (hF : F.IsHomogeneous 3) (hp : Prime F) (hi : FirstIntegrals n F f hf) :
    (cubic F).PartialMap (scheme k m) :=
  ⟨_,(dense_domains hf hF hp hi).2,cubicMap F hf⟩

variable {hsum : F = ∑ s, part f s} (ha : Dominant.Images hsum hf)

include ha in
theorem ambient_image :
    IsDominant (total hf hF hp hi).hom ∧ OnOpen (Dominant.Ambient F f hf) := by
  apply general_image _ ha.ambient
  rintro z ⟨_,x,hx,_,h,_⟩
  obtain ⟨hd,he⟩ := (represents _ _ x hx z).mp h.1
  exact ⟨⟨sourcePoint x hx,hd⟩,he⟩

include ha in
theorem cubic_image :
    IsDominant (restricted hf hF hp hi).hom ∧ OnOpen (Dominant.Restricted hsum hf) := by
  apply general_image _ ha.cubic
  rintro z ⟨_,x,hx,hz,_,h,_⟩
  obtain ⟨u,hu⟩ := (cubic_point hx hF).mpr hz
  obtain ⟨hd,he⟩ := (cubic_realizes hf hu z).mp h.2.1
  exact ⟨⟨u,hd⟩,he⟩

end NcCubic.Paper.Fibres.Weighted
