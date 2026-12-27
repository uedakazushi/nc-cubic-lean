/- A-v66, Definition pg-relative-pois-stack. Interpretation of the PGL
action used in the quotient, including nonreduced test algebras. -/
module
public import NcCubic.PaperRelativePGLChangeArrow

@[expose] public noncomputable section
namespace NcCubic.Paper.RelativePGL
open AlgebraicGeometry CategoryTheory SchemeOrbit RelativeScheme Family LocalTotal
open LinearChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n : ℕ} (h : 0 < n+1)

def GeometricAction : Prop :=
  (∀ (T : Over Base) [IsAffine T.left] [IsLocalRing (Global T)]
      (g : T ⟶ object (n+1)) (x y : T ⟶ Pairs (n+1))
      (X Y : Representative (n+1) (Global T)),
    (localPairs h x).val = localClass X → (localPairs h y).val = localClass Y →
      ((projectivePairAction h).act g x = y ↔ GeometricArrow (value (n+1) T g) X Y)) ∧
  (∀ (T : Over Base) [IsAffine T.left] (g : T ⟶ object (n+1)) (x y : T ⟶ Total h),
    (projectivePairAction h).act g (x ≫ pairMap h) = y ≫ pairMap h ↔
      ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsLocalRing B] (f : Global T →ₐ[ℂ] B),
        GeometricArrow (Point.base f (value (n+1) T g))
          (((pairFraming h).read T x).base f.toRingHom)
          (((pairFraming h).read T y).base f.toRingHom)) ∧
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (F G : Equation (n+1) A)
      (g : Change (n+1) A) (hg : Change.cubic g F.form = G.form),
    (∀ D : Bivector F, ∃! E, Pushes F G (overIso F G g hg) D E) ∧
    (∀ (k : Change (n+1) A) (hk : Change.cubic k F.form = G.form),
      Point.change g = Point.change k →
      LinearChange.map F G g hg = LinearChange.map F G k hk) ∧
    ∀ (B : Type) [CommRing B] (e : A →+* B),
      LinearChange.map (F.base e) (G.base e) (Change.base e g) (LinearChange.base F G g hg e) ≫
        SchemeAut.transport G (G.base e) e rfl =
        SchemeAut.transport F (F.base e) e rfl ≫ LinearChange.map F G g hg

theorem geometric_action (hN : 5 ≤ n+1) : GeometricAction h :=
  ⟨fun _ _ _ => action_geometric_local h hN,fun _ _ => action_geometric h hN,
    fun _ _ _ F G g hg => ⟨unique_pushforward F G g hg hN,
      fun k hk e => LinearChange.map_eq F G g hg k hk ((Point.change_eq_iff _ _).mp e),
      fun _ _ => natural F G g hg⟩⟩

end NcCubic.Paper.RelativePGL
