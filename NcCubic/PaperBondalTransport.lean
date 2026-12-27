/- Transport the joins and dimension bounds from the adapted projective
embedding to the actual vanishing schemes of the original bivector.
Equality of kernels is used throughout, including for the whole locus. -/
module
public import NcCubic.PaperBondalPower

@[expose] public noncomputable section
namespace NcCubic.Paper.Bondal
open Geometry MvPolynomial AlgebraicGeometry CategoryTheory BlockRank JacobianBlocks Join
attribute [local instance] MvPolynomial.gradedAlgebra
variable {n k m : ℕ} {Z S : Scheme} {g : Z ⟶ S} {F : Poly k m} {f : Potentials k m}
    (r : Z ⟶ Degeneracy.space k m) (π : AlgebraicBivector g)

def InsideOriginal (f : Potentials k m) (j : ℕ) : Prop :=
  ∃ (p : Fin k → Ternary) (hc : ∀ s, Curve (planes f s) (p s)) (T : Finset (Fin k)),
    T.card = j+1 ∧ (joinIdeal T m hc).toIdeal = vanishingIdeal ℂ {x | Product T m p x} ∧
    IsIntegral (scheme (joinIdeal T m hc)) ∧
    topologicalKrullDim (scheme (joinIdeal T m hc)) = ↑(2*j+1) ∧
    ∃ i : scheme (joinIdeal T m hc) ⟶ (powerIdeal π j).subscheme, IsClosedImmersion i ∧
      i ≫ (powerIdeal π j).subschemeι ≫ r = inclusion (joinIdeal T m hc)

def OriginalBounds (f : Potentials k m) (n : ℕ) : Prop :=
  ∀ j : ℕ, (j < k → InsideOriginal r π f j) ∧ (k ≤ j → powerIdeal π j = ⊥) ∧
    (2*j < n → ↑(2*j+1) ≤ topologicalKrullDim (powerIdeal π j).subscheme)

variable [IsClosedImmersion r] (hF : F.IsHomogeneous 3) (j : ℕ)
    (h : ((powerIdeal π j).subschemeι ≫ r).ker = rankIdeal hF j)

/-- The isomorphism is over the original common projective ambient scheme. -/
def powerIso : (powerIdeal π j).subscheme ≅ (rankIdeal hF j).subscheme := by
  have he : (rankIdeal hF j).subschemeι.ker = ((powerIdeal π j).subschemeι ≫ r).ker :=
    (rankIdeal hF j).ker_subschemeι.trans h.symm
  let e := IsClosedImmersion.lift (rankIdeal hF j).subschemeι
    ((powerIdeal π j).subschemeι ≫ r) he.le
  have : IsIso e := IsClosedImmersion.isIso_lift _ _ he
  exact asIso e

theorem powerIso_hom :
    (powerIso r π hF j h).hom ≫ (rankIdeal hF j).subschemeι =
      (powerIdeal π j).subschemeι ≫ r :=
  IsClosedImmersion.lift_fac _ _ _

theorem powerIso_inv :
    (powerIso r π hF j h).inv ≫ (powerIdeal π j).subschemeι ≫ r =
      (rankIdeal hF j).subschemeι := by
  rw [← powerIso_hom r π hF j h,Iso.inv_hom_id_assoc]

include h in
theorem powerIso_exists : ∃! e : (powerIdeal π j).subscheme ≅ (rankIdeal hF j).subscheme,
    e.hom ≫ (rankIdeal hF j).subschemeι = (powerIdeal π j).subschemeι ≫ r := by
  refine ⟨powerIso r π hF j h,powerIso_hom r π hF j h,fun e he => Iso.ext ?_⟩
  exact (cancel_mono (rankIdeal hF j).subschemeι).mp (he.trans (powerIso_hom r π hF j h).symm)

include h in
theorem transport_inside (hi : Inside hF f j) : InsideOriginal r π f j := by
  obtain ⟨p,hc,T,hT,hI,hi,hd,i,hi',he⟩ := hi
  refine ⟨p,hc,T,hT,hI,hi,hd,i ≫ (powerIso r π hF j h).inv,inferInstance,?_⟩
  rw [Category.assoc,powerIso_inv,he]

include h in
theorem transport_dimension :
    topologicalKrullDim (powerIdeal π j).subscheme =
      topologicalKrullDim (rankIdeal hF j).subscheme :=
  IsHomeomorph.topologicalKrullDim_eq _ (powerIso r π hF j h).hom.homeomorph.isHomeomorph

/-- Equal scheme-theoretic images of a closed immersion and its
restriction to a closed subscheme imply that the subscheme is all of Z. -/
theorem full_of_image_eq (D : Z.IdealSheafData) (hD : (D.subschemeι ≫ r).ker = r.ker) :
    D = ⊥ :=
  (Scheme.isIso_subschemeι_iff_eq_bot D).mp
    (IsClosedImmersion.isIso_of_ker_eq _ r D.subschemeι rfl hD)

/-- On the input scheme the rank condition contains the same projective
joins, with the inclusion commuting over the ambient projective space. -/
theorem transport (hr : r.ker = Degeneracy.cubicIdeal hF)
    (hpow : ∀ j, ((powerIdeal π j).subschemeι ≫ r).ker = rankIdeal hF j)
    (hb : Bounds hF f n) : OriginalBounds r π f n := by
  intro t
  obtain ⟨-,hi,hfull,hd⟩ := hb t
  refine ⟨fun ht => transport_inside r π hF t (hpow t) (hi ht),?_,?_⟩
  · intro ht
    exact full_of_image_eq r _ ((hpow t).trans ((hfull ht).trans hr.symm))
  · rw [transport_dimension r π hF t (hpow t)]
    exact hd

end NcCubic.Paper.Bondal
