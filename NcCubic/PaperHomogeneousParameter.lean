/- On a suitable affine piece of the parameter scheme the orbit lands
in the chosen affine open of X and passes through its geometric generic
point. This gives an injective pullback without a reducedness assumption
on the parameter scheme. -/
module
public import NcCubic.PaperHomogeneousFamily
public import NcCubic.PaperHomogeneousRefine
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public noncomputable section
namespace NcCubic.Paper.Homogeneous.Family
open AlgebraicGeometry CategoryTheory Geometry
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme} {f : X ⟶ Spec (CommRingCat.of ℂ)} {g : Y ⟶ Spec (CommRingCat.of ℂ)}
variable {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]

theorem parameter [LocallyOfFiniteType g] {F : Family g f} {x : Point f ℂ}
    (h : F.Transitive x) (U : X.Opens) (p : Point f K) (hp : p.In U) :
    ∃ (B : Type) (_r : CommRing B) (_a : Algebra ℂ B) (_h : Algebra.FiniteType ℂ B)
      (s : Point g B) (e : B →ₐ[ℂ] K), (F.orbit x s).In U ∧ (F.orbit x s).map e = p := by
  obtain ⟨t,ht⟩ := h K p
  obtain ⟨W,hW⟩ := t.affine_neighborhood
  let : Algebra ℂ Γ(Y,W.val) := (AffineSmoothness.coefficientMap g W.val).toAlgebra
  let : Algebra.FiniteType ℂ Γ(Y,W.val) := Point.finiteType g W
  let q := Point.universal g W
  let e := t.algValue W.val hW
  have he : (F.orbit x q).map e = p :=
    (F.orbit_map x q e).trans ((congrArg (F.orbit x) (t.map_universal W hW)).trans ht)
  have hu : ((F.orbit x q).map e).In U := he.symm ▸ hp
  obtain ⟨B,r,a,fin,α,β,hα,hβ⟩ := Point.refine_affine _ _ _ hu
  refine ⟨B,r,a,fin,q.map α,β,?_,?_⟩
  · rwa [← F.orbit_map]
  · rw [← F.orbit_map,Point.map_map,hβ,he]

theorem geometric_generic (f : X ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral X]
    (U : X.affineOpens) [Nonempty U.val] :
    ∃ (L : Type) (_k : Field L) (_a : Algebra ℂ L) (_h : IsAlgClosed L)
      (p : Point f L) (hp : p.In U.val), Function.Injective (p.value U.val hp) := by
  let A := Γ(X,U.val)
  let : Algebra ℂ A := (AffineSmoothness.coefficientMap f U.val).toAlgebra
  let L := AlgebraicClosure (FractionRing A)
  let e := (IsScalarTower.toAlgHom ℂ (FractionRing A) L).comp
    (IsScalarTower.toAlgHom ℂ A (FractionRing A))
  have hi : Function.Injective e :=
    (algebraMap (FractionRing A) L).injective.comp (IsFractionRing.injective A (FractionRing A))
  let p := Point.universal f U
  have hp := Point.universal_in f U
  refine ⟨L,inferInstance,inferInstance,inferInstance,p.map e,hp.map e,?_⟩
  intro a b hab
  apply hi
  rw [Point.value_map _ _ _ hp,Point.value_map _ _ _ hp,Point.value_universal,
    Point.value_universal] at hab
  exact hab

end NcCubic.Paper.Homogeneous.Family
