/- The descended PGL action on pairs is geometric. On a local
base the projective arrow acts through its scheme isomorphism,
and transports every regular-function bracket by this isomorphism.
The criterion tests all local algebras, including nonreduced ones. -/
module
public import NcCubic.PaperRelativePGLChangeNatural
public import NcCubic.PaperRelativePGLChangeUnique
public import NcCubic.PaperRelativePGLLocalObjects

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family LocalTotal
open LinearChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

def GeometricArrow (m : Point (n+1) A) (X Y : Representative (n+1) A) : Prop :=
  ∃ g : Change (n+1) A, Point.change g = m ∧
    ∃ hg : Change.cubic g X.equation.form = Y.equation.form,
      Pushes X.equation Y.equation (overIso X.equation Y.equation g hg)
        (X.equation.bivector X.tensor) (Y.equation.bivector Y.tensor)

theorem geometric_iff (hN : 5 ≤ n+1) (m : Point (n+1) A)
    (X Y : Representative (n+1) A) :
    GeometricArrow m X Y ↔
      ∃ g : Change (n+1) A, Point.change g = m ∧ Carries (RelativeGroup.Point.change g) X Y := by
  unfold GeometricArrow
  refine exists_congr fun g => and_congr_right fun _ => ?_
  rw [carries_change]
  constructor
  · rintro ⟨h,he⟩
    exact Representative.ext (Equation.ext h) ((pushes_iff _ _ g h hN _ _).mp he)
  intro h
  have hg : Change.cubic g X.equation.form = Y.equation.form :=
    congrArg (fun x : Representative (n+1) A => x.equation.form) h
  exact ⟨hg,(pushes_iff _ _ g hg hN _ _).mpr (congrArg Representative.tensor h)⟩

theorem arrow_geometric (hN : 5 ≤ n+1) (m : Point (n+1) A)
    (X Y : Representative (n+1) A) :
    Arrow m X Y ↔ ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : A →ₐ[ℂ] B),
      GeometricArrow (Point.base f m) (X.base f.toRingHom) (Y.base f.toRingHom) := by
  rw [arrow_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => (geometric_iff hN _ _ _).symm

theorem geometric_local [IsLocalRing A] (hN : 5 ≤ n+1) (m : Point (n+1) A)
    (X Y : Representative (n+1) A) :
    (localEquiv (n+1) A).symm m • localClass X = localClass Y ↔ GeometricArrow m X Y := by
  have key (g : Change (n+1) A) :
      (localEquiv (n+1) A).symm (Point.change g) = Matrix.ProjGenLinGroup.mk g.1 :=
    (localEquiv _ _).symm_apply_eq.mpr (ofClass_project g).symm
  rw [geometric_iff hN]
  constructor
  · intro h
    obtain ⟨g,rfl⟩ := Point.lift m
    rw [key,action_mk,localClass_eq_iff] at h
    obtain ⟨u,hu⟩ := h
    exact ⟨(g.1,u),(Point.change_eq_iff _ _).mpr rfl,(carries_change _ _ _).mpr hu⟩
  rintro ⟨g,rfl,hg⟩
  rw [key,action_mk,localClass_eq_iff]
  exact ⟨g.2,(carries_change _ _ _).mp hg⟩

variable {T : Over Base} [IsAffine T.left] (h : 0 < n+1) (hN : 5 ≤ n+1)

include hN in
theorem action_geometric (g : T ⟶ object (n+1)) (x y : T ⟶ Total h) :
    (projectivePairAction h).act g (x ≫ pairMap h) = y ≫ pairMap h ↔
      ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : Global T →ₐ[ℂ] B),
        GeometricArrow (Point.base f (value (n+1) T g))
          (((pairFraming h).read T x).base f.toRingHom)
          (((pairFraming h).read T y).base f.toRingHom) :=
  ((pairFraming h).act_iff g x y).trans (arrow_geometric hN _ _ _)

include hN in
theorem action_geometric_local [IsLocalRing (Global T)] (g : T ⟶ object (n+1))
    (x y : T ⟶ Pairs (n+1)) (X Y : Representative (n+1) (Global T))
    (hx : (localPairs h x).val = localClass X) (hy : (localPairs h y).val = localClass Y) :
    (projectivePairAction h).act g x = y ↔ GeometricArrow (value (n+1) T g) X Y := by
  rw [← (localPairs h).injective.eq_iff,Subtype.ext_iff,localPairs_action,hx,hy]
  exact geometric_local hN _ _ _

end NcCubic.Paper.RelativePGL
