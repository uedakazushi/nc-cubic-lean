/- The PGL action in local frames, and its compatibility with change
of scalars and with all equations, not only their vanishing loci.
Here PGL is the quotient of GL by scalar matrices on trivializing
opens. The action is independent of those lifts. -/
module
public import NcCubic.PaperFamilyPair

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open JacobiEquations MvPolynomial

/-- Sections on an affine open on which the cubic equation has a
chosen generator, modulo changing that generator. -/
abbrev LocalTotal (N : ℕ) (A : Type*) [CommRing A] := Quotient (Representative.related N A)

namespace LocalTotal
variable {N : ℕ} {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]

def localClass (x : Representative N A) : LocalTotal N A := Quotient.mk _ x

theorem localClass_eq_iff (x y : Representative N A) :
    localClass x = localClass y ↔ x.rel y := Quotient.eq

theorem scale_class (x : Representative N A) (u : Aˣ) :
    localClass (x.scale u) = localClass x :=
  ((localClass_eq_iff x _).mpr ⟨u,rfl⟩).symm

def base (f : A →+* B) : LocalTotal N A → LocalTotal N B :=
  Quotient.map (fun x => x.base f) (by
    rintro x _ ⟨u,rfl⟩
    exact ⟨Units.map f.toMonoidHom u,(x.base_scale u f).symm⟩)

theorem base_id (x : LocalTotal N A) : base (RingHom.id A) x = x := by
  induction x using Quotient.inductionOn with
  | _ x => exact congrArg localClass x.base_id

theorem base_comp (f : A →+* B) (g : B →+* D) (x : LocalTotal N A) :
    base (g.comp f) x = base g (base f x) := by
  induction x using Quotient.inductionOn with
  | _ x => exact congrArg localClass (x.base_comp f g)

instance linearAction : MulAction (GLN N A) (LocalTotal N A) where
  smul g := Quotient.map (fun x => x.change g) (by
    rintro x _ ⟨u,rfl⟩
    exact ⟨u,(x.change_scale u g).symm⟩)
  one_smul x := Quotient.inductionOn x (fun x => congrArg localClass x.change_one)
  mul_smul g h x := Quotient.inductionOn x (fun x => congrArg localClass (x.change_mul g h))

theorem scalar_trivial (u : Aˣ) (x : LocalTotal N A) : scalar N u • x = x := by
  induction x using Quotient.inductionOn with
  | _ x => exact (congrArg localClass (x.change_scalar u)).trans (scale_class x _)

instance projectiveAction : MulAction (PGLN N A) (LocalTotal N A) :=
  Matrix.ProjGenLinGroup.mulActionOfGL scalar_trivial

theorem action_mk (g : GLN N A) (x : Representative N A) :
    Matrix.ProjGenLinGroup.mk g • localClass x = localClass (x.change g) := rfl

theorem action_base (f : A →+* B) (g : PGLN N A) (x : LocalTotal N A) :
    base f (g • x) = Matrix.ProjGenLinGroup.map f g • base f x := by
  obtain ⟨g,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  induction x using Quotient.inductionOn with
  | _ x => exact congrArg localClass (x.base_change g f)

def bracket : LocalTotal N A → Pair N A :=
  Quotient.lift (fun x => contraction x.equation.form (ordered x.tensor)) (by
    rintro x _ ⟨u,rfl⟩
    exact (contraction_scale u x.equation.form x.tensor).symm)

def ideal : LocalTotal N A → Ideal A :=
  Quotient.lift (fun x => equationsIdeal x.equation.form (ordered x.tensor)) (by
    rintro x _ ⟨u,rfl⟩
    simp only [Representative.scale,Equation.scale,ordered_smul]
    exact (equationsIdeal_rescale x.equation.form (ordered x.tensor) u).symm)

theorem bracket_action (g : GLN N A) (x : LocalTotal N A) :
    bracket (Matrix.ProjGenLinGroup.mk g • x) = bivectorTransform g (bracket x) := by
  induction x using Quotient.inductionOn with
  | _ x => exact contraction_transform g x.equation.form x.tensor

theorem ideal_action (g : PGLN N A) (x : LocalTotal N A) : ideal (g • x) = ideal x := by
  obtain ⟨g,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  induction x using Quotient.inductionOn with
  | _ x => exact equations_transform g x.equation.form x.tensor

theorem bracket_base (f : A →+* B) (x : LocalTotal N A) (i j : Fin N) :
    bracket (base f x) i j = map f (bracket x i j) := by
  induction x using Quotient.inductionOn with
  | _ x => exact contraction_base f x.equation.form x.tensor i j

theorem ideal_base (f : A →+* B) (x : LocalTotal N A) :
    ideal (base f x) = Ideal.map f (ideal x) := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change equationsIdeal (map f x.equation.form) (ordered (tensorBase f x.tensor)) =
      Ideal.map f (equationsIdeal x.equation.form (ordered x.tensor))
    rw [ordered_base,equationsIdeal_map]

theorem ideal_zero_iff (x : Representative N A) :
    ideal (localClass x) = ⊥ ↔ Jacobi x.equation.form x.tensor := by
  have he := ideal_le_iff x.equation.form x.tensor (RingHom.id A)
  have hker : RingHom.ker (RingHom.id A) = ⊥ := by ext; rfl
  rw [hker,le_bot_iff,map_id,tensorBase_id] at he
  exact he

end LocalTotal
end NcCubic.Paper.Family
