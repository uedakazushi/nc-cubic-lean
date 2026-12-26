/- Compatibility on projective trivializing opens. The quotient
action is well defined independently of the local lift to GL. -/
module
public import NcCubic.PaperFamilyLocalAction

@[expose] public noncomputable section
namespace NcCubic.Paper.Family
open MvPolynomial JacobiEquations
variable {N : ℕ} {A B : Type*} [CommRing A] [CommRing B]

def ActionLaw (N : ℕ) (A : Type*) [CommRing A] : Prop :=
  (∀ (g h : Change N A), Change.pull (g*h) = (Change.pull h).comp (Change.pull g)) ∧
  (∀ (u : Aˣ), Change.pull (Change.center N u) = AlgHom.id A _) ∧
  (∀ (g : Change N A) (F : Form N A),
    universalIdeal F = (universalIdeal (Change.cubic g F)).map
      (Change.transition g).toRingEquiv.toRingHom ∧
    ∀ p : Parameters N A, Change.descend g F (quotient _ p) = quotient F (Change.pull g p)) ∧
  (∀ (g : GLN N A) (x : Representative N A),
    Matrix.ProjGenLinGroup.mk g • LocalTotal.localClass x = LocalTotal.localClass (x.change g)) ∧
  (∀ (u : Aˣ) (x : LocalTotal N A), scalar N u • x = x) ∧
  (∀ (g : GLN N A) (x : LocalTotal N A),
    LocalTotal.bracket (Matrix.ProjGenLinGroup.mk g • x) =
      bivectorTransform g (LocalTotal.bracket x)) ∧
  (∀ (g : PGLN N A) (x : LocalTotal N A), LocalTotal.ideal (g • x) = LocalTotal.ideal x)

theorem action_law (N : ℕ) (A : Type*) [CommRing A] : ActionLaw N A :=
  ⟨Change.pull_mul,Change.pull_center,fun g F => ⟨Change.transition_ideal g F,Change.descend_mk g F⟩,
    LocalTotal.action_mk,LocalTotal.scalar_trivial,LocalTotal.bracket_action,LocalTotal.ideal_action⟩

def ActionBaseLaw (N : ℕ) (f : A →+* B) : Prop :=
  (∀ x : LocalTotal N A,
    LocalTotal.ideal (LocalTotal.base f x) = Ideal.map f (LocalTotal.ideal x)) ∧
  (∀ (g : PGLN N A) (x : LocalTotal N A),
    LocalTotal.base f (g • x) = Matrix.ProjGenLinGroup.map f g • LocalTotal.base f x) ∧
  (∀ (g : PGLN N A) (x : LocalSolutions N A),
    LocalSolutions.base f (g • x) = Matrix.ProjGenLinGroup.map f g • LocalSolutions.base f x)

theorem actionBase_law (N : ℕ) (f : A →+* B) : ActionBaseLaw N f :=
  ⟨LocalTotal.ideal_base f,LocalTotal.action_base f,LocalSolutions.action_base f⟩

end NcCubic.Paper.Family
