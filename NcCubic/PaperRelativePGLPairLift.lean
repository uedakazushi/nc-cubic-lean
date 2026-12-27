/- Lifting affine points of the projective Jacobi scheme in each
standard coefficient chart. The proof uses all polynomial equations. -/
module
public import NcCubic.PaperRelativePGLBaseLift
public import NcCubic.PaperRelativePGLInverse
public import NcCubic.PaperRelativePGLExistence

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family Family.Incidence
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} (hN : 0 < N) {T : Over Base} [IsAffine T.left] (d : Coeff N)

theorem pair_unique {x y : Framed N (Global T)}
    (hx : coefficients x.val.equation.form d = 1) (hy : coefficients y.val.equation.form d = 1)
    (he : pairClass hN x = pairClass hN y) : x = y :=
  pairForm_unique d hx (Charts.normalized_unique (S := T.left) (JacobiGrading N)
    (coord_degree (jacobiIdeal N) d) (pairSections x) (pairSections y) _ _
    ((pairSections_spec x d).trans hx) ((pairSections_spec y d).trans hy) he)

theorem pair_lift (x : T ⟶ Pairs N) (hx : InPairChart d x) :
    ∃ y : Framed N (Global T), coefficients y.val.equation.form d = 1 ∧ pairTarget hN y = x := by
  let p := x.left ≫ pairInclude N
  have hp : Set.range p ⊆ chart (jacobiIdeal N) d := by
    rintro _ ⟨t,rfl⟩
    change (p ≫ Incidence.project (jacobiIdeal N)) t ∈ coeffOpen d
    dsimp only [p]
    rw [Category.assoc,← forget_inc,← Category.assoc]
    exact hx ⟨t,rfl⟩
  obtain ⟨r,hr,he⟩ := Charts.exists_of_chart (JacobiGrading N) (coord_degree _ d) p hp
  obtain ⟨F,hF,hf⟩ := base_lift hN d (x ≫ forgetPairs N) hx
  have hs : Ideal.span (Set.range ((r.comp (JacobiCoeff N).toRingHom) ∘ X)) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨d,hr⟩
  have hB := Charts.irrelevant (S := T.left) (coeffGrading N) X coeff_degree _ hs
  have hR := Charts.irrelevant (S := T.left) (JacobiGrading N) JacobiCoord
    (coord_degree _) r (show Ideal.span (Set.range (r ∘ JacobiCoord)) = ⊤ from hs)
  have hv : r.comp (JacobiCoeff N).toRingHom = baseForm (A := Global T) F := by
    apply Charts.normalized_unique (S := T.left) (coeffGrading N) (coeff_degree d) _ _ hB
      (Charts.irrelevant (S := T.left) _ X coeff_degree _ (base_span hN F)) hr
      ((baseForm_X F d).trans hF)
    refine (Charts.project (S := T.left) (coeffGrading N) (JacobiGrading N) X coeff_degree
      (JacobiCoeff N) (irrelevant_parameters _) r hs).symm.trans ?_
    change Proj.fromOfGlobalSections (JacobiGrading N) r hR ≫ Incidence.project _ =
      baseClass hN F
    rw [he hR,← baseTarget_inc,hf,Over.comp_left,Category.assoc x.left (forgetPairs N).left,forget_inc]
    exact Category.assoc _ _ _
  obtain ⟨y,hy,hyr⟩ := pairForm_exists (A := Global T) d r F hF hv
  refine ⟨y,by rw [hy,hF],Over.OverMorphism.ext ?_⟩
  rw [← cancel_mono (pairInclude N),pairTarget_inc]
  exact (from_congr (S := T.left) (JacobiGrading N) (pairSections y) r hyr _ hR).trans (he hR)

end NcCubic.Paper.RelativePGL
