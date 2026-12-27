/- Pull back the adapted projective charts to a given closed model
of the split cubic. Either summand cuts out the effective Cartier
divisor in that model. -/
module
public import NcCubic.PaperEllipticGeometry
public import NcCubic.PaperEllipticPoisson
public import NcCubic.PaperDegeneracyCanonical

@[expose] public noncomputable section
namespace NcCubic.Paper.Split.Original
open AlgebraicGeometry CategoryTheory MvPolynomial
open CriticalCover (embedding locus)
open Degeneracy (space chart sections normalize)
open ResidualZero (FixedSmooth)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Z : Scheme} (r : Z ⟶ space 2 0) [IsClosedImmersion r]
    {g : Forms} (hg : FixedSmooth g) (hr : r.ker = H hg)
    (I : Z.IdealSheafData) (hi : (I.subschemeι ≫ r).ker = D hg) (a : Coord)

abbrev openAt : Z.affineOpens := ⟨_,(chart a).2.preimage r⟩

abbrev A := Γ(Z,r ⁻¹ᵁ (chart a).1)

def restrict : sections a →+* A r a := (r.app (chart a).1).hom
def value : S →+* A r a := (restrict r a).comp (normalize a)

theorem restrict_surjective : Function.Surjective (restrict r a) :=
  r.app_surjective _ (chart a).2

theorem value_surjective : Function.Surjective (value r a) :=
  (restrict_surjective r a).comp (Bondal.normalize_surjective a)

include hr in
theorem cubic_iso : ∃ e : Z ≅ locus (cubic hg), e.hom ≫ embedding (cubic hg) = r := by
  have h : (embedding (cubic hg)).ker = r.ker := (cubic_ker hg).trans hr.symm
  have := IsClosedImmersion.isIso_lift _ _ h
  exact ⟨asIso (IsClosedImmersion.lift (embedding (cubic hg)) r h.le),
    IsClosedImmersion.lift_fac _ _ _⟩

include hr in
theorem restrict_ker : RingHom.ker (restrict r a) = (H hg).ideal (chart a) := by
  rw [← hr,Scheme.Hom.ker_apply]
  rfl

theorem image_ideal :
    (I.subschemeι ≫ r).ker.ideal (chart a) = (I.ideal (openAt r a)).comap (restrict r a) := by
  rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ideal_map_of_isAffineHom,
    Scheme.IdealSheafData.ker_subschemeι]
  rfl

include hi in
theorem chart_ideal : I.ideal (openAt r a) = ((D hg).ideal (chart a)).map (restrict r a) := by
  rw [← hi,image_ideal,Ideal.map_comap_of_surjective _ (restrict_surjective r a)]

include hr hi in
theorem principal (s : Fin 2) :
    I.ideal (openAt r a) = Ideal.span {value r a (term g s)} := by
  have hker : RingHom.ker (restrict r a) = (cubic hg).toIdeal.map (normalize a) := by
    rw [restrict_ker r hg hr,← cubic_ker,chart_image]
  rw [chart_ideal r hg I hi,← divisor_ker,chart_image,cubic_span hg s,Ideal.map_sup,
    Ideal.map_sup,← hker,(Ideal.map_eq_bot_iff_le_ker (restrict r a)).mpr le_rfl,
    bot_sup_eq,Ideal.map_span,Set.image_singleton,Ideal.map_span,Set.image_singleton]
  rfl

include hr in
theorem term_ne (s : Fin 2) : value r a (term g s) ≠ 0 := by
  intro h
  have hm : normalize a (term g s) ∈ RingHom.ker (restrict r a) := h
  apply equation_ne hg a s
  change normalize a (term g s) ∈ RingHom.ker (restrictChart hg a)
  rw [ker_restrict,← chart_image,cubic_ker,← restrict_ker r hg hr]
  exact hm

include hr hi in
theorem cartier : Stacks.Divisors.IsEffectiveCartierDivisor I := by
  obtain ⟨e,_⟩ := cubic_iso r hg hr
  have := cubic_integral hg
  have : IsIntegral Z := IsIntegral.of_isIso e.inv
  apply Stacks.Divisors.isEffectiveCartierDivisor_of_forall_mem_support
  intro x _
  obtain ⟨u,hu⟩ := Stacks.ProjectiveSpace.exists_mem_basicOpen_X (r x)
  have hx : x ∈ ((openAt r u) : Set Z) := hu
  have : Nonempty (openAt r u).1 := ⟨x,hx⟩
  exact ⟨_,_,hx,principal r hg hr I hi u 0,mem_nonZeroDivisors_of_ne_zero (term_ne r hg hr u 0)⟩

end NcCubic.Paper.Split.Original
