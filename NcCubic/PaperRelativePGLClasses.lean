/- Projectivization of framed objects. The resulting scheme maps
are invariant under changes of frame, including over nonreduced
test schemes. -/
module
public import NcCubic.PaperRelativePGLScaling
public import NcCubic.PaperRelativePGLProjection

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family Family.Incidence
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {N : ℕ} (hN : 0 < N) {T D : Over Base}
def pairSections (x : Framed N (Global T)) :
    @RingHom (JacobiRing N) Γ(T.left,⊤)
      (@CommRing.toCommSemiring (JacobiRing N) inferInstance).toNonAssocSemiring
      (@CommRing.toCommSemiring Γ(T.left,⊤) inferInstance).toNonAssocSemiring :=
  pairForm (A := Global T) x

theorem pairSections_spec (x : Framed N (Global T)) (e : Coeff N) :
    pairSections x (JacobiCoord e) = coefficients x.val.equation.form e :=
  pairForm_coord x e


include hN in
theorem base_span (F : Equation N (Global T)) :
    Ideal.span (Set.range (baseForm F ∘ X)) = ⊤ := by
  rw [show baseForm F ∘ X = coefficients F.form from funext (baseForm_X F)]
  exact F.coefficients_span hN

include hN in
theorem pair_span (x : Framed N (Global T)) :
    Ideal.span (Set.range (pairSections x ∘ JacobiCoord)) = ⊤ := by
  rw [show pairSections x ∘ JacobiCoord = coefficients x.val.equation.form from funext (pairSections_spec _)]
  exact x.val.equation.coefficients_span hN

def baseClass (hN : 0 < N) (F : Equation N (Global T)) : T.left ⟶ projective N :=
  Proj.fromOfGlobalSections (coeffGrading N) (baseForm (A := Global T) F)
    (Charts.irrelevant (S := T.left) _ X coeff_degree _ (base_span hN F))

def pairClass (hN : 0 < N) (x : Framed N (Global T)) : T.left ⟶ Incidence.space (jacobiIdeal N) :=
  Proj.fromOfGlobalSections (JacobiGrading N) (pairSections x)
    (Charts.irrelevant (S := T.left) _ JacobiCoord (coord_degree _) _ (pair_span hN x))

theorem from_congr {S : Scheme.{0}} {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (f g : A →+* Γ(S,⊤)) (he : f = g)
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
    (hg : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map g = ⊤) :
    Proj.fromOfGlobalSections 𝒜 f hf = Proj.fromOfGlobalSections 𝒜 g hg := by
  subst g
  rfl

theorem baseClass_natural (F : Equation N (Global T)) (f : D ⟶ T) :
    f.left ≫ baseClass hN F = baseClass hN (F.base (pull f).toRingHom) := by
  refine (Charts.natural (S := T.left) (T := D.left) (coeffGrading N) X coeff_degree
    (baseForm (A := Global T) F) (base_span hN F) f.left).trans ?_
  exact from_congr (S := D.left) (coeffGrading N) _ _ (baseForm_base F (pull f)) _ _

theorem pairClass_natural (x : Framed N (Global T)) (f : D ⟶ T) (y : Framed N (Global D))
    (he : y.val = x.val.base (pull f).toRingHom) :
    f.left ≫ pairClass hN x = pairClass hN y := by
  refine (Charts.natural (S := T.left) (T := D.left) (A := JacobiRing N) (ι := Coeff N) (JacobiGrading N) (@JacobiCoord N)
    (coord_degree (jacobiIdeal N)) (pairSections x) (pair_span hN x) f.left).trans ?_
  exact from_congr (S := D.left) (A := JacobiRing N) (JacobiGrading N) _ _ (pairForm_base x (pull f) y he) _ _

theorem forget_class (x : Framed N (Global T)) :
    pairClass hN x ≫ Incidence.project (jacobiIdeal N) = baseClass hN x.val.equation := by
  have ht : Ideal.span (Set.range (((pairSections x).comp (JacobiCoeff N).toRingHom) ∘ X)) = ⊤ := by
    exact pair_span hN x
  refine (Charts.project (S := T.left) (coeffGrading N) (JacobiGrading N) X coeff_degree
    (JacobiCoeff N) (irrelevant_parameters _) (pairSections x) ht).trans ?_
  exact from_congr (S := T.left) (coeffGrading N) _ _ (pairForm_baseForm x) _ _

theorem baseClass_scale (F : Equation N (Global T)) (u : (Global T)ˣ) :
    baseClass hN F = baseClass hN (F.scale u) :=
  Charts.equal (S := T.left) (coeffGrading N) X coeff_degree (baseForm (A := Global T) F)
    (baseForm (A := Global T) (F.scale u)) (base_span hN F) (base_span hN (F.scale u)) u
    (baseForm_scale F u)

theorem pairClass_scale (x y : Framed N (Global T)) (u : (Global T)ˣ)
    (he : y.val = x.val.scale u) : pairClass hN x = pairClass hN y :=
  Charts.equal (S := T.left) (A := JacobiRing N) (ι := Coeff N) (JacobiGrading N) (@JacobiCoord N) (coord_degree (jacobiIdeal N))
    (pairSections x) (pairSections y) (pair_span hN x) (pair_span hN y) u
    (pairForm_scale x y u he)

end NcCubic.Paper.RelativePGL
