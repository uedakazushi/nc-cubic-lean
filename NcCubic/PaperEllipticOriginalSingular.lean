/- The Jacobian singular scheme and its reduction on a closed model
of the fourfold. Pushforward is injective here, and identifies
reduction with the radical in the ambient space. -/
module
public import NcCubic.PaperEllipticOriginalTangent

@[expose] public noncomputable section
namespace NcCubic.Paper.Split.Original
open AlgebraicGeometry CategoryTheory MvPolynomial
open Degeneracy (space chart normalize)
open ResidualZero (FixedSmooth)
open Scheme.IdealSheafData
attribute [local instance] MvPolynomial.gradedAlgebra

section Comparison
variable {Z : Scheme} (r : Z ⟶ space 2 0) [IsClosedImmersion r]

theorem map_inj : Function.Injective (fun I : Z.IdealSheafData => I.map r) := by
  intro I K h
  have htop : (⨆ a, (openAt r a).1) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,ha⟩ := Stacks.ProjectiveSpace.exists_mem_basicOpen_X (r x)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a,ha⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top (openAt r) htop
  intro u
  apply Ideal.comap_injective_of_surjective _ (restrict_surjective r u)
  rw [← image_ideal,← image_ideal]
  exact congrArg (fun J : (space 2 0).IdealSheafData => J.ideal (chart u)) h

theorem image_comap (J : (space 2 0).IdealSheafData) (h : r.ker ≤ J) :
    (J.comap r).map r = J := by
  let i := IsClosedImmersion.lift r J.subschemeι (h.trans J.ker_subschemeι.ge)
  have hi : i.ker.map r = J := by
    rw [map_ker,show i ≫ r = J.subschemeι from IsClosedImmersion.lift_fac _ _ _,
      ker_subschemeι]
  exact le_antisymm ((Scheme.IdealSheafData.map_mono r
    (le_map_iff_comap_le.mp hi.ge)).trans hi.le) (le_map_comap J r)

theorem comap_of_image {I : Z.IdealSheafData} {J : (space 2 0).IdealSheafData}
    (h : (I.subschemeι ≫ r).ker = J) : J.comap r = I := by
  apply map_inj r
  change (J.comap r).map r = I.map r
  have he : I.map r = J := h
  have hr : r.ker ≤ J := by
    rw [← he,← Scheme.IdealSheafData.map_bot r]
    exact Scheme.IdealSheafData.map_mono r bot_le
  rw [he,image_comap r J hr]

theorem image_radical (I : Z.IdealSheafData) : I.radical.map r = (I.map r).radical := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [ideal_map_of_isAffineHom,radical_ideal,radical_ideal]
  dsimp only
  rw [ideal_map_of_isAffineHom,Ideal.comap_radical]

end Comparison

variable {Z : Scheme} (r : Z ⟶ space 2 0) [IsClosedImmersion r]
    {g : Forms} (hg : FixedSmooth g) (hr : r.ker = H hg)
    (I K : Z.IdealSheafData) (hi : (I.subschemeι ≫ r).ker = D hg)
    (hz : (K.subschemeι ≫ r).ker = rankIdeal hg 0)
    (u : Coord)

include hr in
theorem singular_image : ((singular hg).comap r).map r = singular hg := by
  apply image_comap
  rw [hr]
  exact (show H hg ≤ rankIdeal hg 1 from le_sup_left).trans
    ((pfaffian hg).le.trans le_sup_left)

include hr hz in
theorem singular_radical : ((singular hg).comap r).radical = K := by
  apply map_inj r
  change ((singular hg).comap r).radical.map r = K.map r
  rw [image_radical,singular_image r hg hr,singular_reduction]
  exact hz.symm

include hr hi in
theorem singular_ideal :
    ((singular hg).comap r).ideal (openAt r u) =
      I.ideal (openAt r u) ⊔ Ideal.span (Set.range fun i => value r u (minors g i)) := by
  have e : ((singular hg).comap r).ideal (openAt r u) =
      ((singular hg).ideal (chart u)).map (restrict r u) := by
    have h := (image_ideal r ((singular hg).comap r) u).symm.trans
      (congrArg (fun J : (space 2 0).IdealSheafData => J.ideal (chart u)) (singular_image r hg hr))
    rw [← h,Ideal.map_comap_of_surjective _ (restrict_surjective r u)]
  rw [e,singular,ideal_sup,Pi.sup_apply,Ideal.map_sup,← chart_ideal r hg I hi,
    Degeneracy.cut_chart,Ideal.map_span,← Set.range_comp]
  rfl

include hr hi hz in
theorem reduced_ideal :
    K.ideal (openAt r u) = (I.ideal (openAt r u) ⊔
      Ideal.span (Set.range fun i => value r u (minors g i))).radical := by
  rw [← singular_radical r hg hr K hz,radical_ideal]
  exact congrArg Ideal.radical (singular_ideal r hg hr I hi u)

end NcCubic.Paper.Split.Original
