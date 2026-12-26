/- Local representatives of the total space and their equivalence
under a change of generator of the tautological line. -/
module
public import NcCubic.PaperFamilyLine
public import NcCubic.PaperFamilyCovariance

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open JacobiEquations MvPolynomial

@[ext] structure Representative (N : ℕ) (A : Type*) [CommRing A] where
  equation : Equation N A
  tensor : Exterior N A

variable {N : ℕ} {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
namespace Representative
variable (x : Representative N A)

def scale (u : Aˣ) : Representative N A := ⟨x.equation.scale u,(↑u⁻¹ : A) • x.tensor⟩
def change (g : GLN N A) : Representative N A :=
  ⟨x.equation.change g,tensorTransform g x.tensor⟩
def base (f : A →+* B) : Representative N B := ⟨x.equation.base f,tensorBase f x.tensor⟩

theorem scale_one : x.scale 1 = x := by
  ext1 <;> simp [scale,Equation.scale_one]

theorem scale_scale (u v : Aˣ) : (x.scale u).scale v = x.scale (v*u) := by
  ext1
  · exact Equation.scale_scale _ _ _
  · simp only [scale,mul_inv_rev,Units.val_mul,smul_smul,mul_comm]

theorem change_scale (u : Aˣ) (g : GLN N A) : (x.scale u).change g = (x.change g).scale u :=
  Representative.ext (x.equation.scale_change _ _) ((tensorTransform g).map_smul _ _)

theorem change_scalar (u : Aˣ) : x.change (scalar N u) = x.scale (u⁻¹^3) := by
  ext1
  · exact Equation.ext (by simp only [change,scale,Equation.change,Equation.scale,
      transform_scalar u x.equation.homogeneous,Units.val_pow_eq_pow_val])
  · simp only [change,scale,tensorTransform_scalar,← inv_pow,inv_inv,Units.val_pow_eq_pow_val]

theorem change_one : x.change 1 = x := by
  ext1
  · exact Equation.ext (by simp only [change,Equation.change,transform_one,AlgHom.id_apply])
  · simp only [change,tensorTransform_one,LinearMap.id_apply]

theorem change_mul (g h : GLN N A) : x.change (g*h) = (x.change h).change g := by
  ext1
  · exact Equation.ext (by simp only [change,Equation.change,transform_mul,AlgHom.comp_apply])
  · simp only [change,tensorTransform_mul,LinearMap.comp_apply]

theorem base_scale (u : Aˣ) (f : A →+* B) :
    (x.scale u).base f = (x.base f).scale (Units.map f.toMonoidHom u) := by
  ext1
  · exact x.equation.scale_base u f
  · simp only [base,scale,tensorBase_smul,← map_inv]
    rfl

theorem base_change (g : GLN N A) (f : A →+* B) :
    (x.change g).base f = (x.base f).change (Matrix.GeneralLinearGroup.map f g) :=
  Representative.ext (x.equation.change_base _ _) (tensorTransform_base _ _ _).symm

theorem base_id : x.base (RingHom.id A) = x :=
  Representative.ext (Equation.ext (map_id _)) (tensorBase_id _)

theorem base_comp (f : A →+* B) (g : B →+* D) :
    x.base (g.comp f) = (x.base f).base g :=
  Representative.ext (Equation.ext (map_map _ _ _).symm) (tensorBase_comp _ _ _)

def rel (y : Representative N A) : Prop := ∃ u, x.scale u = y

def related (N : ℕ) (A : Type*) [CommRing A] : Setoid (Representative N A) where
  r := rel
  iseqv := by
    refine ⟨fun x => ⟨1,x.scale_one⟩,?_,?_⟩
    · rintro x _ ⟨u,rfl⟩
      exact ⟨u⁻¹,by rw [scale_scale,inv_mul_cancel,scale_one]⟩
    · rintro x _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨v*u,(x.scale_scale u v).symm⟩

theorem rel_iff_bundle (hN : 0 < N) (y : Representative N A) :
    x.rel y ↔ ∃ h : y.equation.line = x.equation.line,
      x.equation.onOverlap y.equation h (y.equation.frame hN y.tensor) =
        x.equation.frame hN x.tensor := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨x.equation.scale_line u,x.equation.frame_scale hN u x.tensor⟩
  · rcases y with ⟨F,Q⟩
    rintro ⟨h,he⟩
    obtain ⟨u,rfl,_⟩ := (x.equation.line_eq_iff hN F).mp h
    have ht : (↑u⁻¹ : A) • x.tensor = Q := by
      apply ((x.equation.scale u).frame hN).injective
      apply (x.equation.onOverlap _ (x.equation.scale_line u)).injective
      exact (x.equation.frame_scale hN u x.tensor).trans he.symm
    exact ⟨u,Representative.ext rfl ht⟩

end Representative
end NcCubic.Paper.Family
