/- The geometric interpretation of A-v66, def:pg-relative-pois-stack.
A moving isomorphism has a matrix locally on the base. Only the
central scaling is ambiguous, also over nonreduced rings. -/
module
public import NcCubic.PolarMovingGeometric
public import NcCubic.PolarNeighborhoodCover

@[expose] public noncomputable section
namespace NcCubic.Paper.Moving
open AlgebraicGeometry CategoryTheory Family RelativePGL
open SchemeAut (over)
open Neighborhood (onBasic atPrime)
open LinearChange (Pushes)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

theorem linear_on_cover (hN : 5 ≤ n+1) {F G : Equation (n+1) A}
    (φ : over F ≅ over G) :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ t ∈ s, IsLinear (onBasic φ t) := by
  apply finite_linear_cover
  intro p hp
  exact local_linear hN _ _ (atPrime φ p)

def LocalLinearization (n : ℕ) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A],
    (∀ (F G : Equation (n+1) A) (φ : over F ≅ over G),
      (∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ t ∈ s, IsLinear (onBasic φ t)) ∧
      (∀ g : Change (n+1) A, Induces φ g →
        ∀ k, Induces φ k ↔ ∃! u : Aˣ, g * Change.center (n+1) u = k) ∧
      ∀ [IsLocalRing A], IsLinear φ ∧ ∀ D : Bivector F, ∃! E, Pushes F G φ D E) ∧
    ∀ [IsLocalRing A] (X Y : Representative (n+1) A),
      Function.Bijective (realize (X := X) (Y := Y))

theorem localLinearization (hN : 5 ≤ n+1) : LocalLinearization n := by
  intro R _ _
  constructor
  · intro F G φ
    refine ⟨linear_on_cover hN φ,fun _ hg _ => hg.center_iff (by omega),?_⟩
    intro hR
    refine ⟨local_linear hN F G φ,?_⟩
    obtain ⟨g,hg,rfl⟩ := exists_change hN F G φ
    exact LinearChange.unique_pushforward F G g hg hN
  · intro hR X Y
    exact (pairEquiv hN X Y).bijective

end NcCubic.Paper.Moving
