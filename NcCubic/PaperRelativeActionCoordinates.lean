/- The affine coefficient and Jacobi schemes, tested on arbitrary
complex algebras. -/
module
public import NcCubic.PaperRelativeAmbient
public import NcCubic.PaperFamilyChange

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativeAction
open MvPolynomial JacobiEquations Family Relative
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

abbrev Cubic (N : ℕ) (A : Type) [CommRing A] := {F : Form N A // F.IsHomogeneous 3}
abbrev Couple (N : ℕ) (A : Type) [CommRing A] :=
  {x : Cubic N A × Exterior N A // Jacobi x.1.val x.2}
abbrev PairRing (N : ℕ) := Ambient N ⧸ Relative.equations N

def Cubic.base (f : A →ₐ[ℂ] B) (F : Cubic N A) : Cubic N B :=
  ⟨map f.toRingHom F.val,F.property.map _⟩
def Couple.base (f : A →ₐ[ℂ] B) (x : Couple N A) : Couple N B :=
  ⟨(x.val.1.base f,tensorBase f.toRingHom x.val.2),jacobi_base (F := x.val.1.val) (P := x.val.2) f.toRingHom x.property⟩

def cubicPoints (N : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] :
    (CoefficientRing N →ₐ[ℂ] A) ≃ Cubic N A where
  toFun f := ⟨ofCoeffs (fun d => f (X d)),ofCoeffs_homogeneous _⟩
  invFun F := aeval (coefficients F.val)
  left_inv f := by ext; simp [coefficients_ofCoeffs]
  right_inv F := Subtype.ext ((congrArg ofCoeffs (funext (aeval_X (coefficients F.val)))).trans
    (ofCoeffs_coefficients F.property))

theorem cubicPoints_base (f : CoefficientRing N →ₐ[ℂ] A) (g : A →ₐ[ℂ] B) :
    cubicPoints N B (g.comp f) = (cubicPoints N A f).base g :=
  Subtype.ext (map_ofCoeffs g.toRingHom _).symm

theorem evaluate_C_apply (F : Cubic N A) (P : Exterior N A) (p : CoefficientRing N) :
    evaluate F.val P (C p) = (cubicPoints N A).symm F p := by
  have he : (evaluate F.val P).comp (IsScalarTower.toAlgHom ℂ (CoefficientRing N) (Ambient N)) =
      (cubicPoints N A).symm F := by
    apply MvPolynomial.algHom_ext
    intro d
    exact (evaluate_C F.val P d).trans (aeval_X _ _).symm
  exact DFunLike.congr_fun he p

theorem evaluate_points (F : Cubic N A) (P : Exterior N A) :
    (evaluate F.val P).toRingHom = ((parametersEquiv N A A).symm P).toRingHom.comp
      (map ((cubicPoints N A).symm F).toRingHom) := by
  apply MvPolynomial.ringHom_ext'
  · apply RingHom.ext
    intro p
    simp [RingHom.comp_apply,evaluate_C_apply,parametersEquiv]
  · intro s
    simp [evaluate_X,parametersEquiv]

theorem generic_specialization (F : Cubic N A) :
    map ((cubicPoints N A).symm F).toRingHom (genericForm N) = F.val := by
  rw [genericForm,map_ofCoeffs]
  exact congrArg Subtype.val ((cubicPoints N A).apply_symm_apply F)

theorem pair_equations (F : Cubic N A) (P : Exterior N A) :
    Relative.equations N ≤ RingHom.ker (evaluate F.val P).toRingHom ↔ Jacobi F.val P := by
  rw [evaluate_points]
  change _ ≤ Ideal.comap (map ((cubicPoints N A).symm F).toRingHom)
    (RingHom.ker ((parametersEquiv N A A).symm P).toRingHom) ↔ _
  rw [← Ideal.map_le_iff_le_comap,Relative.equations,← universalIdeal_map,generic_specialization,
    universalIdeal_le_ker_iff,Equiv.apply_symm_apply]
  rw [show algebraMap A A = RingHom.id A from rfl,map_id]
  exact Iff.rfl

end NcCubic.Paper.RelativeAction
