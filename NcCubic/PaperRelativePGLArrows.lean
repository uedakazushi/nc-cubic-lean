/- Arrows of the projective action, tested on local frames, are
represented on the cover of chosen generators by the weighted
group. Both directions apply to arbitrary, possibly nonreduced,
complex algebras. -/
module
public import NcCubic.PaperRelativePGLRecover
public import NcCubic.PaperRelativePGLLocal
public import NcCubic.PaperRelativeActionLaw
public import NcCubic.PaperFamilyProjective

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open Family JacobiEquations MvPolynomial
open RelativeGroup (cubic tensor)
attribute [local instance] coeffFintype
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

def Carries (x : RelativeGroup.Point N A) (X Y : Representative N A) : Prop :=
  cubic x.val X.equation.form = Y.equation.form ∧ tensor x.val X.tensor = Y.tensor

theorem Carries.base {x : RelativeGroup.Point N A} {X Y : Representative N A}
    (h : Carries x X Y) (f : A →ₐ[ℂ] B) :
    Carries (RelativeGroup.Point.base f x) (X.base f.toRingHom) (Y.base f.toRingHom) :=
  ⟨(RelativeGroup.cubic_base f.toRingHom _ _).symm.trans (congrArg (map f.toRingHom) h.1),
    (RelativeGroup.tensor_base f.toRingHom _ _).symm.trans
      (congrArg (tensorBase f.toRingHom) h.2)⟩

theorem carries_change (g : Change N A) (X Y : Representative N A) :
    Carries (RelativeGroup.Point.change g) X Y ↔ (X.change g.1).scale g.2 = Y := by
  simp only [Carries,RelativeGroup.Point.change,RelativeGroup.cubic_raw _ X.equation.homogeneous,
    RelativeGroup.tensor_raw]
  exact ⟨fun h => Representative.ext (Equation.ext h.1) h.2,
    fun h => ⟨congrArg (fun z : Representative N A => z.equation.form) h,
      congrArg Representative.tensor h⟩⟩

variable [NeZero N]

def Arrow (m : Point N A) (X Y : Representative N A) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : A →ₐ[ℂ] B),
    (localEquiv N B).symm (Point.base f m) • LocalTotal.localClass (X.base f.toRingHom) =
      LocalTotal.localClass (Y.base f.toRingHom)

theorem arrow_iff (m : Point N A) (X Y : Representative N A) :
    Arrow m X Y ↔ ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : A →ₐ[ℂ] B),
      ∃ g : Change N B, Point.change g = Point.base f m ∧
        Carries (RelativeGroup.Point.change g) (X.base f.toRingHom) (Y.base f.toRingHom) := by
  have key (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (g : Change N B) :
      (localEquiv N B).symm (Point.change g) = Matrix.ProjGenLinGroup.mk g.1 :=
    (localEquiv N B).symm_apply_eq.mpr (ofClass_project g).symm
  constructor
  · intro h B _ _ _ f
    obtain ⟨g,hg⟩ := Point.lift (Point.base f m)
    have e := h B f
    rw [← hg,key,LocalTotal.action_mk,LocalTotal.localClass_eq_iff] at e
    obtain ⟨u,hu⟩ := e
    refine ⟨(g.1,u),?_,(carries_change _ _ _).mpr hu⟩
    rw [← hg,Point.change_eq_iff]
    rfl
  · intro h B _ _ _ f
    obtain ⟨g,hg,he⟩ := h B f
    rw [← hg,key,LocalTotal.action_mk,LocalTotal.localClass_eq_iff]
    exact ⟨g.2,(carries_change _ _ _).mp he⟩

theorem arrow_of_carries {x : RelativeGroup.Point N A} {X Y : Representative N A}
    (h : Carries x X Y) : Arrow (projection N A x) X Y := by
  rw [arrow_iff]
  intro B _ _ _ f
  obtain ⟨g,hg⟩ := RelativeGroup.Point.lift (RelativeGroup.Point.base f x)
  refine ⟨g,?_,by rw [hg]; exact h.base f⟩
  rw [← projection_base,← hg,projection_change]

end NcCubic.Paper.RelativePGL
