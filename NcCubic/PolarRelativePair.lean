/- The chosen cubic cuts out the ordinary affine Jacobi scheme,
functorially including nonreduced test schemes. -/
module
public import NcCubic.PolarRelativePoint

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeOrbit Family
open RelativeAction RelativeScheme RelativeGroup JacobiEquations
open scoped CategoryTheory.MonoidalCategory CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

open ProjectiveAut (Poisson)
variable {N : ℕ} [NeZero N] (F : Equation N ℂ) (hN : 0 < N) {S T : Over Base}

def poissonValue (T : Over Base) : (T ⟶ Poisson F) ≃
    {P : Exterior N (Global T) // Jacobi (fixedCubic F (Global T)).val P} :=
  (hom (ChartAlgebra F.form) T).trans (solutions F.form)

omit [NeZero N] in
theorem poissonValue_comp (f : S ⟶ T) (x : T ⟶ Poisson F) :
    (poissonValue F S (f ≫ x)).val =
      tensorBase (pull f).toRingHom (poissonValue F T x).val := by
  change (solutions F.form (hom _ _ (f ≫ x))).val = _
  rw [RelativeScheme.hom_comp,solutions_comp]
  rfl

def pair (x : T ⟶ Poisson F) : Couple N (Global T) :=
  ⟨(fixedCubic F (Global T),(poissonValue F T x).val),(poissonValue F T x).property⟩

omit [NeZero N] in
theorem pair_base (f : S ⟶ T) (x : T ⟶ Poisson F) :
    (pair F x).base (pull f) = pair F (f ≫ x) :=
  Subtype.ext (Prod.ext (fixedCubic_base F _) (poissonValue_comp F _ _).symm)

def fullPair (x : T ⟶ Poisson F) : T ⟶ PairSpace N :=
  (valuePair N T).symm (pair F x)

theorem value_fullPair (x : T ⟶ Poisson F) :
    valuePair N T (fullPair F x) = pair F x :=
  (valuePair N T).apply_symm_apply _

theorem fullPair_comp (f : S ⟶ T) (x : T ⟶ Poisson F) :
    f ≫ fullPair F x = fullPair F (f ≫ x) := by
  apply (valuePair N S).injective
  rw [show valuePair N S (f ≫ fullPair F x) = (valuePair N T (fullPair F x)).base (pull f)
    from (pairs N).map_comp f _,value_fullPair,value_fullPair,pair_base]

theorem fullPair_forget (x : T ⟶ Poisson F) :
    fullPair F x ≫ forgetPair N = constantCubic F T := by
  apply (valueCubic N T).injective
  rw [value_forget,value_fullPair,value_constant]
  rfl

theorem fullPair_injective : Function.Injective (fullPair F (T := T)) := by
  intro x y h
  have e := congrArg (valuePair N T) h
  rw [value_fullPair,value_fullPair] at e
  exact (poissonValue F T).injective (Subtype.ext (congrArg (fun p => p.val.2) e))

theorem through_fullPair (y : T ⟶ PairSpace N) (h : y ≫ forgetPair N = constantCubic F T) :
    ∃ x : T ⟶ Poisson F, fullPair F x = y := by
  have e := congrArg (valueCubic N T) h
  rw [value_forget,value_constant] at e
  let p := valuePair N T y
  have hp : Jacobi (fixedCubic F (Global T)).val p.val.2 := by
    rw [← e]
    exact p.property
  refine ⟨(poissonValue F T).symm ⟨p.val.2,hp⟩, (valuePair N T).injective ?_⟩
  rw [value_fullPair]
  apply Subtype.ext
  refine Prod.ext e.symm ?_
  change (poissonValue F T ((poissonValue F T).symm _)).val = _
  rw [Equiv.apply_symm_apply]

end NcCubic.Paper.RelativeFibre
